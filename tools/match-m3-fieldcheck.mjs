// Statement assumption K1: does each verifier reject a public signal >= r (not reduced mod r)?  Concrete calls, local, read-only.
// The runtime code of the 27 verifiers as deployed on one chain (saved by match-m3-onchain.mjs as <chain>-<circuit>-<addr>.hex) is run by a small
// EVM interpreter (below; only the opcodes the verifiers use before their first precompile call) on calldata
//   verifyProof(uint256[2] pA, uint256[2][2] pB, uint256[2] pC, uint256[N] pubSignals)
// with a fixed dummy proof (pA, pB, pC = small numbers: the proof is never judged; execution stops at the first STATICCALL, the first
// pairing-related precompile call, which is what happens only AFTER the field checks). For every public signal position i and every value
// v in {r, r+1, 2^256-1} (all >= r): the call must RETURN 32 bytes of 0 (false) without any STATICCALL. Control: all signals < r (0, 1, r-1):
// execution must reach the first STATICCALL, so the interpreter is not returning false for another reason.
// usage: DEPS_DIR=... node match-m3-fieldcheck.mjs <m3 dir with <chain>-*.hex> <chain>
import { createRequire } from "module";
import fs from "fs";
const require = createRequire(process.env.DEPS_DIR + "/");
const { keccak256, toBytes } = require("viem");
const R = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;
const M = (1n << 256n);
const dir = process.argv[2], chain = process.argv[3];
function run(code, calldata) {
  const stack = [], mem = new Map(); let msize = 0; let pc = 0; let steps = 0;
  const jd = new Set(); for (let i = 0; i < code.length;) { const o = code[i]; if (o === 0x5b) jd.add(i); i += (o >= 0x60 && o <= 0x7f) ? o - 0x5f + 1 : 1; }
  const pop = () => { if (!stack.length) throw new Error("stack underflow"); return stack.pop(); };
  const mstore8 = (a, v) => { mem.set(a, v & 0xffn); msize = Math.max(msize, Math.ceil((a + 1) / 32) * 32); };
  const mload = (a) => { let v = 0n; for (let i = 0; i < 32; i++) v = (v << 8n) | (mem.get(a + i) ?? 0n); msize = Math.max(msize, Math.ceil((a + 32) / 32) * 32); return v; };
  const mstore = (a, v) => { for (let i = 31; i >= 0; i--) { mstore8(a + i, v & 0xffn); v >>= 8n; } };
  const cd = (a) => { let v = 0n; for (let i = 0; i < 32; i++) v = (v << 8n) | BigInt(calldata[a + i] ?? 0); return v; };
  for (;;) {
    if (++steps > 2_000_000) throw new Error("step limit");
    if (pc >= code.length) return { stop: true };
    const op = code[pc];
    if (op >= 0x60 && op <= 0x7f) { const n = op - 0x5f; let v = 0n; for (let i = 0; i < n; i++) v = (v << 8n) | BigInt(code[pc + 1 + i] ?? 0); stack.push(v); pc += 1 + n; continue; }
    if (op >= 0x80 && op <= 0x8f) { stack.push(stack[stack.length - (op - 0x7f)]); pc++; continue; }
    if (op >= 0x90 && op <= 0x9f) { const k = op - 0x8f, t = stack.length - 1; [stack[t], stack[t - k]] = [stack[t - k], stack[t]]; pc++; continue; }
    switch (op) {
      case 0x00: return { stop: true };
      case 0x01: { const a = pop(), b = pop(); stack.push((a + b) % M); break; }
      case 0x02: { const a = pop(), b = pop(); stack.push((a * b) % M); break; }
      case 0x03: { const a = pop(), b = pop(); stack.push((a - b + M) % M); break; }
      case 0x04: { const a = pop(), b = pop(); stack.push(b === 0n ? 0n : a / b); break; }
      case 0x05: { const a = pop(), b = pop(); const sa = a >= (1n << 255n) ? a - M : a, sb = b >= (1n << 255n) ? b - M : b; stack.push(sb === 0n ? 0n : ((sa / sb) + M) % M); break; }
      case 0x06: { const a = pop(), b = pop(); stack.push(b === 0n ? 0n : a % b); break; }
      case 0x10: { const a = pop(), b = pop(); stack.push(a < b ? 1n : 0n); break; }
      case 0x11: { const a = pop(), b = pop(); stack.push(a > b ? 1n : 0n); break; }
      case 0x12: { const a = pop(), b = pop(); const sa = a >= (1n << 255n) ? a - M : a, sb = b >= (1n << 255n) ? b - M : b; stack.push(sa < sb ? 1n : 0n); break; }
      case 0x13: { const a = pop(), b = pop(); const sa = a >= (1n << 255n) ? a - M : a, sb = b >= (1n << 255n) ? b - M : b; stack.push(sa > sb ? 1n : 0n); break; }
      case 0x14: { const a = pop(), b = pop(); stack.push(a === b ? 1n : 0n); break; }
      case 0x15: { stack.push(pop() === 0n ? 1n : 0n); break; }
      case 0x16: { const a = pop(), b = pop(); stack.push(a & b); break; }
      case 0x17: { const a = pop(), b = pop(); stack.push(a | b); break; }
      case 0x18: { const a = pop(), b = pop(); stack.push(a ^ b); break; }
      case 0x19: { stack.push(M - 1n - pop()); break; }
      case 0x1b: { const s = pop(), v = pop(); stack.push(s >= 256n ? 0n : (v << s) % M); break; }
      case 0x1c: { const s = pop(), v = pop(); stack.push(s >= 256n ? 0n : v >> s); break; }
      case 0x0a: { const a = pop(), b = pop(); stack.push(a ** b % M); break; }
      case 0x20: { const o = Number(pop()), l = Number(pop()); const bs = []; for (let i = 0; i < l; i++) bs.push(Number(mem.get(o + i) ?? 0n)); stack.push(BigInt(keccak256(Uint8Array.from(bs)))); break; }
      case 0x34: stack.push(0n); break;                              // CALLVALUE
      case 0x35: stack.push(cd(Number(pop()))); break;
      case 0x36: stack.push(BigInt(calldata.length)); break;
      case 0x38: stack.push(BigInt(code.length)); break;
      case 0x50: pop(); break;
      case 0x51: stack.push(mload(Number(pop()))); break;
      case 0x52: { const a = Number(pop()), v = pop(); mstore(a, v); break; }
      case 0x53: { const a = Number(pop()), v = pop(); mstore8(a, v); break; }
      case 0x56: { const d = Number(pop()); if (!jd.has(d)) throw new Error("bad jump"); pc = d; continue; }
      case 0x57: { const d = Number(pop()), c = pop(); if (c !== 0n) { if (!jd.has(d)) throw new Error("bad jump"); pc = d; continue; } break; }
      case 0x58: stack.push(BigInt(pc)); break;
      case 0x59: stack.push(BigInt(msize)); break;
      case 0x5a: stack.push(10_000_000n); break;                     // GAS
      case 0x5b: break;
      case 0x5f: stack.push(0n); break;                              // PUSH0
      case 0xf3: { const o = Number(pop()), l = Number(pop()); const out = []; for (let i = 0; i < l; i++) out.push(Number(mem.get(o + i) ?? 0n)); return { ret: out }; }
      case 0xfd: { const o = Number(pop()), l = Number(pop()); return { revert: l }; }
      case 0xfa: return { staticcall: true, to: pop() };               // STATICCALL: first precompile call reached
      default: throw new Error("unsupported opcode 0x" + op.toString(16) + " at pc " + pc);
    }
    pc++;
  }
}
const names = ["deposit", "ragequit"]; for (let n = 1; n <= 5; n++) for (let m = 1; m <= 5; m++) names.push(`transact_${n}x${m}`);
const files = fs.readdirSync(dir).filter((f) => f.startsWith(chain + "-") && f.endsWith(".hex"));
const word = (v) => { const b = []; for (let i = 31; i >= 0; i--) b.push(Number((v >> BigInt(8 * i)) & 0xffn)); return b; };
let allOk = true;
for (const c of names) {
  const f = files.find((x) => x.split("-").slice(1).join("-").startsWith(c + "-"));
  const code = Uint8Array.from(Buffer.from(fs.readFileSync(`${dir}/${f}`, "utf8").trim().replace(/^0x/, ""), "hex"));
  const npub = c === "deposit" ? 4 : c === "ragequit" ? 7 : Number(c[9]) + Number(c[11]) + 6;
  const sig = keccak256(toBytes(`verifyProof(uint256[2],uint256[2][2],uint256[2],uint256[${npub}])`)).slice(2, 10);
  const mk = (pubs) => [...Buffer.from(sig, "hex"), ...[1n, 2n, 3n, 4n, 5n, 6n, 7n, 8n].flatMap(word), ...pubs.flatMap(word)];
  const good = Array(npub).fill(0n).map((_, i) => [0n, 1n, R - 1n][i % 3]);
  const g = run(code, mk(good));
  const control = !!g.staticcall;
  let rejected = 0, total = 0, bad = [];
  for (let i = 0; i < npub; i++) for (const v of [R, R + 1n, M - 1n]) {
    const p = good.slice(); p[i] = v; const r = run(code, mk(p)); total++;
    const isFalse = r.ret && r.ret.length === 32 && r.ret.every((x) => x === 0);
    if (isFalse && !r.staticcall) rejected++; else bad.push([i, v.toString().slice(0, 8), JSON.stringify(r).slice(0, 60)]);
  }
  const ok = control && rejected === total; allOk &&= ok;
  console.log(`${c}: ${npub} public signals; control (all < r) reaches the first STATICCALL: ${control}; calls with one signal >= r: ${rejected}/${total} return false without any STATICCALL${bad.length ? "; FAILED " + JSON.stringify(bad.slice(0, 3)) : ""}`);
}
console.log(allOk ? "ALL 27 REJECT A PUBLIC SIGNAL >= r AT EVERY POSITION (values r, r+1, 2^256-1)" : "SOME VERIFIER DID NOT REJECT: see FAILED above");
