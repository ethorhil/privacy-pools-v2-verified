import PP.Main

/-!
# The copy's Poseidon against circomlibjs 0.1.7

`PP.Main.H` is CLean's `Specs.PoseidonOptimized.poseidon` at `params_t2` .. `params_t5`. Each theorem
below says `H.hN a ..` equals the output of circomlibjs 0.1.7 `buildPoseidon` on the same inputs
(10 points: 3 one-input, 3 two-input, 2 three-input, 2 four-input; the inputs include 0, `p - 1`,
and the commitment leaf tag). Proved by kernel evaluation (`decide +kernel`: no `native_decide`, no
extra axiom).

What this supports: that the copy's Poseidon is circomlibjs's Poseidon, on these points only. It is a test, not a proof for all inputs.

Where the numbers came from: `docs/reference/poseidon-vectors/vectors.json`, written by `gen.mjs`
in that folder, run with node against circomlibjs 0.1.7 installed from the npm tarball whose
sha512 equals the lockfile integrity (see the README there).
-/

namespace PP.Vectors

theorem h1_0 :
    PP.Main.H.h1 0 =
      19014214495641488759237505126948346942972912379615652741039992445865937985820 := by
  decide +kernel

theorem h1_1 :
    PP.Main.H.h1 1 =
      18586133768512220936620570745912940619677854269274689475585506675881198879027 := by
  decide +kernel

theorem h1_big :
    PP.Main.H.h1 12345678901234567890 =
      17610922722311195426938483481431943255028223790571250909270476711880232282197 := by
  decide +kernel

theorem h2_1_2 :
    PP.Main.H.h2 1 2 =
      7853200120776062878684798364095072458815029376092732009249414926327459813530 := by
  decide +kernel

theorem h2_0_0 :
    PP.Main.H.h2 0 0 =
      14744269619966411208579211824598458697587494354926760081771325075741142829156 := by
  decide +kernel

theorem h2_big_7 :
    PP.Main.H.h2 21888242871839275222246405745257275088548364400416034343698204186575808495616 7 =
      21328391052510428911943117784894343167259213197724975655497158963443017780476 := by
  decide +kernel

theorem h3_1_2_3 :
    PP.Main.H.h3 1 2 3 =
      6542985608222806190361240322586112750744169038454362455181422643027100751666 := by
  decide +kernel

theorem h3_tag_5_1700000000 :
    PP.Main.H.h3 3791694183000795315792098099581407680958131641292811872617553086713867485913 5 1700000000 =
      14452046771431732517461002572661134915610491496601832980415048842596100953588 := by
  decide +kernel

theorem h4_1_2_3_4 :
    PP.Main.H.h4 1 2 3 4 =
      18821383157269793795438455681495246036402687001665670618754263018637548127333 := by
  decide +kernel

theorem h4_11_22_33_0 :
    PP.Main.H.h4 11 22 33 0 =
      12075294242866337905439469908589153665360782779085400358514879072811679630897 := by
  decide +kernel

end PP.Vectors
