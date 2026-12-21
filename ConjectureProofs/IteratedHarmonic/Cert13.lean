import ConjectureProofs.IteratedHarmonic.PadicLawDefs

/-!
# The certificate and residues at `p = 13`

Explicit harmonic numbers `H_r` (`r ≤ 12`), and `H_{12 m}` up to `H_168`, computed by `norm_num`
in blocks of twelve steps. From them: `HarmonicCert 13`, and the three residues of
`tA 13 = 1/(12 H_12)`, `tAlpha 13 = 1/(156 H_156)`, `tB 13 = 1/(168 H_168)`.
-/

namespace IteratedHarmonic

namespace Cert13

local notation "v" => padicValRat 13

local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

lemma h1_succ (n : ℕ) : h 1 (n + 1) = h 1 n + 1 / ((n + 1 : ℕ) : ℚ) := by
  rw [h_succ_n]; rfl

lemma h1_0 : h 1 0 = 0 := by simp [h]

/-! ### Valuation helpers -/

lemma v_nat {a : ℕ} (ha : ¬ 13 ∣ a) : v (a : ℚ) = 0 := by
  rw [padicValRat.of_nat]; exact_mod_cast multiplicity_eq_zero_of_not_dvd ha

lemma nat_ne {a : ℕ} (ha : ¬ 13 ∣ a) : (a : ℚ) ≠ 0 := by
  intro h0
  have : a = 0 := by exact_mod_cast h0
  exact ha (this ▸ dvd_zero 13)

/-- A quotient of two integers prime to `13` is a `13`-adic unit. -/
lemma v_unit (x : ℚ) (a b : ℕ) (e : x = (a : ℚ) / b) (ha : ¬ 13 ∣ a) (hb : ¬ 13 ∣ b) :
    v x = 0 := by
  rw [e, padicValRat.div (nat_ne ha) (nat_ne hb), v_nat ha, v_nat hb]; simp

/-- `x = 13² a / b` with `a`, `b` prime to `13` has valuation exactly `2`. -/
lemma v_two (x : ℚ) (a b : ℕ) (e : x = 13 ^ 2 * (a : ℚ) / b) (ha : ¬ 13 ∣ a) (hb : ¬ 13 ∣ b) :
    v x = 2 := by
  have h13 : (13 : ℚ) ≠ 0 := by norm_num
  have h13p : v (13 : ℚ) = 1 := by
    have := padicValRat.self (p := 13) (by norm_num)
    exact_mod_cast this
  rw [e, padicValRat.div (mul_ne_zero (pow_ne_zero 2 h13) (nat_ne ha)) (nat_ne hb),
    padicValRat.mul (pow_ne_zero 2 h13) (nat_ne ha), padicValRat.pow, h13p, v_nat ha, v_nat hb]
  simp

/-- A quotient `a / b` with `b` prime to `13` is `13`-integral. -/
lemma nn_of (x : ℚ) (a : ℤ) (b : ℕ) (e : x = (a : ℚ) / b) (hb : ¬ 13 ∣ b) : 0 ≤ v x := by
  by_cases ha : a = 0
  · rw [e, ha]; simp
  · have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    rw [e, padicValRat.div ha' (nat_ne hb), v_nat hb, padicValRat.of_int]
    simp

/-! ### Explicit values -/

lemma h1_1 : h 1 1 = 1 := by
  norm_num [h1_succ, h1_0]

lemma h1_2 : h 1 2 = 3 / 2 := by
  norm_num [h1_succ, h1_0]

lemma h1_3 : h 1 3 = 11 / 6 := by
  norm_num [h1_succ, h1_0]

lemma h1_4 : h 1 4 = 25 / 12 := by
  norm_num [h1_succ, h1_0]

lemma h1_5 : h 1 5 = 137 / 60 := by
  norm_num [h1_succ, h1_0]

lemma h1_6 : h 1 6 = 49 / 20 := by
  norm_num [h1_succ, h1_0]

lemma h1_7 : h 1 7 = 363 / 140 := by
  norm_num [h1_succ, h1_0]

lemma h1_8 : h 1 8 = 761 / 280 := by
  norm_num [h1_succ, h1_0]

lemma h1_9 : h 1 9 = 7129 / 2520 := by
  norm_num [h1_succ, h1_0]

lemma h1_10 : h 1 10 = 7381 / 2520 := by
  norm_num [h1_succ, h1_0]

lemma h1_11 : h 1 11 = 83711 / 27720 := by
  norm_num [h1_succ, h1_0]

lemma h1_12 : h 1 12 = 86021 / 27720 := by
  norm_num [h1_succ, h1_0]

lemma h1_24 : h 1 24 = 1347822955 / 356948592 := by
  rw [h1_succ 23, h1_succ 22, h1_succ 21, h1_succ 20, h1_succ 19, h1_succ 18, h1_succ 17, h1_succ 16, h1_succ 15, h1_succ 14, h1_succ 13, h1_succ 12, h1_12]
  norm_num

lemma h1_36 : h 1 36 = 54801925434709 / 13127595717600 := by
  rw [h1_succ 35, h1_succ 34, h1_succ 33, h1_succ 32, h1_succ 31, h1_succ 30, h1_succ 29, h1_succ 28, h1_succ 27, h1_succ 26, h1_succ 25, h1_succ 24, h1_24]
  norm_num

lemma h1_48 : h 1 48 = 282000222059796592919 / 63245806209101973600 := by
  rw [h1_succ 47, h1_succ 46, h1_succ 45, h1_succ 44, h1_succ 43, h1_succ 42, h1_succ 41, h1_succ 40, h1_succ 39, h1_succ 38, h1_succ 37, h1_succ 36, h1_36]
  norm_num

lemma h1_60 : h 1 60 = 15117092380124150817026911 / 3230237388259077233637600 := by
  rw [h1_succ 59, h1_succ 58, h1_succ 57, h1_succ 56, h1_succ 55, h1_succ 54, h1_succ 53, h1_succ 52, h1_succ 51, h1_succ 50, h1_succ 49, h1_succ 48, h1_48]
  norm_num

lemma h1_72 : h 1 72 = 9112469359293533278712889630349 / 1874681189225708508850515710400 := by
  rw [h1_succ 71, h1_succ 70, h1_succ 69, h1_succ 68, h1_succ 67, h1_succ 66, h1_succ 65, h1_succ 64, h1_succ 63, h1_succ 62, h1_succ 61, h1_succ 60, h1_60]
  norm_num

lemma h1_84 : h 1 84 = 3681181948368536301765969745576439759 / 734184632222154704090370027645633600 := by
  rw [h1_succ 83, h1_succ 82, h1_succ 81, h1_succ 80, h1_succ 79, h1_succ 78, h1_succ 77, h1_succ 76, h1_succ 75, h1_succ 74, h1_succ 73, h1_succ 72, h1_72]
  norm_num

lemma h1_96 : h 1 96 = 3699322246041458103739317199996707235031 / 718766754945489455304472257065075294400 := by
  rw [h1_succ 95, h1_succ 94, h1_succ 93, h1_succ 92, h1_succ 91, h1_succ 90, h1_succ 89, h1_succ 88, h1_succ 87, h1_succ 86, h1_succ 85, h1_succ 84, h1_84]
  norm_num

lemma h1_108 : h 1 108 = 81704399374878842092679986459517574603754626787 / 15521442759214556458772607587176753329489754560 := by
  rw [h1_succ 107, h1_succ 106, h1_succ 105, h1_succ 104, h1_succ 103, h1_succ 102, h1_succ 101, h1_succ 100, h1_succ 99, h1_succ 98, h1_succ 97, h1_succ 96, h1_96]
  norm_num

lemma h1_120 : h 1 120 = 18661952910524692834612799443020757786224277983797 / 3475956553913558034594585593659201286533187398464 := by
  rw [h1_succ 119, h1_succ 118, h1_succ 117, h1_succ 116, h1_succ 115, h1_succ 114, h1_succ 113, h1_succ 112, h1_succ 111, h1_succ 110, h1_succ 109, h1_succ 108, h1_108]
  norm_num

lemma h1_132 : h 1 132 = 9558056277328100952109404834084994469945294494069114222231 / 1749342047920660916901891145781670987072592322134428432000 := by
  rw [h1_succ 131, h1_succ 130, h1_succ 129, h1_succ 128, h1_succ 127, h1_succ 126, h1_succ 125, h1_succ 124, h1_succ 123, h1_succ 122, h1_succ 121, h1_succ 120, h1_120]
  norm_num

lemma h1_144 : h 1 144 = 184902161449769469386338167140903722976082654190226149774661933 / 33312720618553145840562713089120360606823375590405920630576000 := by
  rw [h1_succ 143, h1_succ 142, h1_succ 141, h1_succ 140, h1_succ 139, h1_succ 138, h1_succ 137, h1_succ 136, h1_succ 135, h1_succ 134, h1_succ 133, h1_succ 132, h1_132]
  norm_num

lemma h1_156 : h 1 156 = 324608171531477678750471077007910595882670145346019674530450060979 / 57654069322832863712832344753239922560993779031426369866717648000 := by
  rw [h1_succ 155, h1_succ 154, h1_succ 153, h1_succ 152, h1_succ 151, h1_succ 150, h1_succ 149, h1_succ 148, h1_succ 147, h1_succ 146, h1_succ 145, h1_succ 144, h1_144]
  norm_num

lemma h1_168 : h 1 168 = 468493528449886852505792985269808945952263049156148737595313479412406621 / 82132007700927613716980151091629065776383810155089927540093870701552000 := by
  rw [h1_succ 167, h1_succ 166, h1_succ 165, h1_succ 164, h1_succ 163, h1_succ 162, h1_succ 161, h1_succ 160, h1_succ 159, h1_succ 158, h1_succ 157, h1_succ 156, h1_156]
  norm_num

/-! ### The certificate -/

lemma unit_small (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ 11) : v (h 1 r) = 0 := by
  interval_cases r
  · exact v_unit _ 1 1 (by rw [h1_1]; norm_num) (by norm_num) (by norm_num)
  · exact v_unit _ 3 2 (by rw [h1_2]; norm_num) (by norm_num) (by norm_num)
  · exact v_unit _ 11 6 (by rw [h1_3]; norm_num) (by norm_num) (by norm_num)
  · exact v_unit _ 25 12 (by rw [h1_4]; norm_num) (by norm_num) (by norm_num)
  · exact v_unit _ 137 60 (by rw [h1_5]; norm_num) (by norm_num) (by norm_num)
  · exact v_unit _ 49 20 (by rw [h1_6]; norm_num) (by norm_num) (by norm_num)
  · exact v_unit _ 363 140 (by rw [h1_7]; norm_num) (by norm_num) (by norm_num)
  · exact v_unit _ 761 280 (by rw [h1_8]; norm_num) (by norm_num) (by norm_num)
  · exact v_unit _ 7129 2520 (by rw [h1_9]; norm_num) (by norm_num) (by norm_num)
  · exact v_unit _ 7381 2520 (by rw [h1_10]; norm_num) (by norm_num) (by norm_num)
  · exact v_unit _ 83711 27720 (by rw [h1_11]; norm_num) (by norm_num) (by norm_num)

lemma wol_exact : v (h 1 12) = 2 :=
  v_two _ 509 27720 (by rw [h1_12]; norm_num) (by norm_num) (by norm_num)

lemma no_child (r : ℕ) (hr : r ≤ 11) :
    v (h 1 12 / ((13 : ℕ) : ℚ) ^ 2 + h 1 r) = 0 := by
  interval_cases r
  · exact v_unit _ 509 27720 (by rw [h1_12, h1_0]; norm_num) (by norm_num) (by norm_num)
  · exact v_unit _ 28229 27720 (by rw [h1_12, h1_1]; norm_num) (by norm_num) (by norm_num)
  · exact v_unit _ 42089 27720 (by rw [h1_12, h1_2]; norm_num) (by norm_num) (by norm_num)
  · exact v_unit _ 51329 27720 (by rw [h1_12, h1_3]; norm_num) (by norm_num) (by norm_num)
  · exact v_unit _ 58259 27720 (by rw [h1_12, h1_4]; norm_num) (by norm_num) (by norm_num)
  · exact v_unit _ 63803 27720 (by rw [h1_12, h1_5]; norm_num) (by norm_num) (by norm_num)
  · exact v_unit _ 68423 27720 (by rw [h1_12, h1_6]; norm_num) (by norm_num) (by norm_num)
  · exact v_unit _ 72383 27720 (by rw [h1_12, h1_7]; norm_num) (by norm_num) (by norm_num)
  · exact v_unit _ 9481 3465 (by rw [h1_12, h1_8]; norm_num) (by norm_num) (by norm_num)
  · exact v_unit _ 9866 3465 (by rw [h1_12, h1_9]; norm_num) (by norm_num) (by norm_num)
  · exact v_unit _ 4085 1386 (by rw [h1_12, h1_10]; norm_num) (by norm_num) (by norm_num)
  · exact v_unit _ 4211 1386 (by rw [h1_12, h1_11]; norm_num) (by norm_num) (by norm_num)

end Cert13

theorem harmonicCert_thirteen : HarmonicCert 13 where
  five_le := by norm_num
  unit_small r h1 h2 := Cert13.unit_small r h1 (by omega)
  wol_exact := Cert13.wol_exact
  no_child r hr := Cert13.no_child r (by omega)

/-! ### The residues -/

theorem res13_A : 0 ≤ padicValRat 13 (tA 13 - ((141 : ℕ) : ℚ) / ((13 : ℕ) : ℚ) ^ 2) := by
  refine Cert13.nn_of _ (-411) 509 ?_ (by norm_num)
  unfold tA
  rw [show 13 - 1 = 12 from rfl, W_one_eq, Cert13.h1_12]
  push_cast
  norm_num

theorem res13_alpha : 0 ≤ padicValRat 13 (tAlpha 13 - ((167 : ℕ) : ℚ) / ((13 : ℕ) : ℚ) ^ 2) := by
  refine Cert13.nn_of _ (-24645929026243530609455212329011558001652937799499881844589386769)
    24969859348575206057728544385223891990974626565078436502342312383 ?_ (by norm_num)
  unfold tAlpha
  rw [show 13 * (13 - 1) = 156 from rfl, W_one_eq, Cert13.h1_156]
  push_cast
  norm_num

theorem res13_B : 0 ≤ padicValRat 13 (tB 13 - ((143 : ℕ) : ℚ) / ((13 : ℕ) : ℚ) ^ 2) := by
  refine Cert13.nn_of _ (-30456055384449099903225721851733437386048503990861746196749721387538999)
    36037963726914373269676383482292995842481773012011441353485652262492817 ?_ (by norm_num)
  unfold tB
  rw [show 13 ^ 2 - 1 = 168 from rfl, W_one_eq, Cert13.h1_168]
  push_cast
  norm_num

end IteratedHarmonic
