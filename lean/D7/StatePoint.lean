import D7.StateSign

/-!
# Choosing a test point for one specified type

All products u y^i z^j will be integral powers of one common base,
including negative powers. A base larger than every possible product
of the factor-two bounds separates the two signs at affected centres.
-/

noncomputable section
namespace D7.State
open D7.Trunk

def headValue {K : Type} [CommRing K] (x y z g : K) (s : Side) :=
  ((zeroRows s).map (darkTerm x x y z g 1 x)).prod +
    x*y^effective s*z^Trunk.leaves s * ((zeroRows s).map (darkTerm x x y z g y x)).prod

def contrast (u y z : ℚ) (i j : ℕ) := u*y^i*z^j

variable {u y z a R : ℚ}

lemma abs_equation (s : Side) :
    absList u y z a 1 s - contrast u y z (effective s) (Trunk.leaves s) * absList u y z a y s =
      (-1)^(zeroRows s).card * headValue (-u) y z (-a) s := by
  have e (k : ℚ) : absList u y z a k s = (-1)^(zeroRows s).card *
      ((zeroRows s).map (darkTerm (-u) (-u) y z (-a) k (-u))).prod := by
    have he : absDark u y z a k = fun c => (-1) * darkTerm (-u) (-u) y z (-a) k (-u) c :=
      funext fun _ => (neg_one_mul _).symm
    simp only [absList,he,Multiset.prod_map_mul,Multiset.map_const',
      Multiset.prod_replicate]
  rw [e,e,headValue,contrast]
  ring

lemma Test.head_ne (h : Test u y z a) {s : Side} (hs : zeroRows s ≠ 0)
    (hr : 2^(zeroRows s).card < R)
    (he : ∀ i j, 1 ≤ contrast u y z i j ∨ contrast u y z i j * R ≤ 1) :
    headValue (-u) y z (-a) s ≠ 0 := by
  intro hz
  obtain ⟨ha,hb,hc⟩ := h.list_bound hs
  have e := abs_equation (u:=u) (y:=y) (z:=z) (a:=a) s
  rw [hz,mul_zero,sub_eq_zero] at e
  let d := contrast u y z (effective s) (Trunk.leaves s)
  have hd : 0 < d := mul_pos (mul_pos h.pos (pow_pos (zero_lt_one.trans h.large) _))
    (pow_pos h.zpos _)
  rcases he (effective s) (Trunk.leaves s) with hk|hk
  · exact ((hb.trans_le (le_mul_of_one_le_left (ha.trans hb).le hk)).ne e)
  have hq := mul_lt_mul_of_pos_left hr hd
  have lt := mul_lt_mul_of_pos_right (hq.trans_le hk) ha
  rw [mul_assoc,one_mul] at lt
  exact ((lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc hd.le) lt).ne e.symm)

def pointX (R : ℚ) (p : Kind) := (R^p.2)⁻¹
def pointY (R : ℚ) (n : ℕ) (p : Kind) := R^(n*p.2)
def pointZ (R : ℚ) (n : ℕ) (p : Kind) := (R^(n*p.1-1))⁻¹
def pointA (u y z : ℚ) := (1-u)*(y-z)/(1-z)

lemma point_relation (hz : z < 1) : y*(1+ -u) + -pointA u y z =
    z*(1+ -u + -pointA u y z) := by
  unfold pointA
  have h := sub_pos.mpr hz
  field_simp
  ring

lemma test_from (hu : 0 < u) (hu' : u ≤ 1/2) (hy : 1 < y)
    (huy : 1 < u*y) (hz : 0 < z) (hz' : z < 1) :
    Test u y z (pointA u y z) := by
  refine ⟨hu,hu',hy,huy,hz,hz',?_⟩
  rw [pointA,le_div_iff₀ (sub_pos.mpr hz')]
  calc
    _ ≤ (1-u)*y*(1-z) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
        (zero_lt_one.trans hy).le) (sub_pos.mpr hz').le
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      linarith [mul_pos hz (sub_pos.mpr hy)]

lemma point_test (hr : 2 ≤ R) {n : ℕ} (hn : 2 ≤ n) {p : Kind}
    (hd : 0 < p.1) (hh : 0 < p.2) :
    Test (pointX R p) (pointY R n p) (pointZ R n p)
      (pointA (pointX R p) (pointY R n p) (pointZ R n p)) := by
  have h : 1 < R := by linarith
  have hp := zero_lt_one.trans h
  have h1 : p.2 < n*p.2 := by nlinarith
  have h2 : 1 < n*p.1 := by nlinarith
  unfold pointX pointY pointZ
  apply test_from
  · positivity
  · rw [←one_div,div_le_div_iff₀ (pow_pos hp _) (by norm_num : (0:ℚ)<2),one_mul,one_mul]
    exact hr.trans (by simpa using pow_le_pow_right₀ h.le (show 1 ≤ p.2 from hh))
  · exact one_lt_pow₀ h (by omega)
  · rw [←div_eq_inv_mul,one_lt_div (pow_pos hp _)]
    exact pow_lt_pow_right₀ h h1
  · positivity
  rw [inv_lt_one₀ (pow_pos hp _)]
  exact one_lt_pow₀ h (by omega)

end D7.State

