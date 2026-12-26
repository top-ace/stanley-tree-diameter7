import D7.StateHensel

/-!
# Separating branch types at x=2, z=3

Raising two binomials to the opposite degrees gives a Bézout
obstruction. The 2-adic valuation distinguishes the degrees, and
the powers of three then distinguish the labels.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def seed (h : ℕ) : ℚ := 2*3^h
def block (p : Kind) : Uni := 1+C (seed p.2)*X^p.1

lemma seed_pos (h : ℕ) : 0 < seed h := by unfold seed; positivity

lemma seed_inj : Function.Injective seed := by
  intro i j h
  exact (pow_right_strictMono₀ (show (1:ℚ)<3 by norm_num)).injective
    (mul_left_cancel₀ (show (2:ℚ) ≠ 0 by norm_num) h)

lemma twos (i j : ℕ) : Nat.factorization ((2*3^i)^j) 2 = j := by
  have he := Nat.factorization_eq_zero_of_not_dvd (show ¬(2:ℕ) ∣ 3 by decide)
  simp [Nat.factorization_pow,Nat.factorization_mul (show (2:ℕ) ≠ 0 by decide)
    (show (3:ℕ)^i ≠ 0 by positivity),Nat.prime_two.factorization,he]

lemma seed_power {p q : Kind} (hp : 0 < p.1)
    (h : (-seed p.2)^q.1 = (-seed q.2)^p.1) : p=q := by
  have e := congrArg abs h
  rw [abs_pow,abs_pow,abs_neg,abs_neg,abs_of_pos (seed_pos _),abs_of_pos (seed_pos _)] at e
  have en : ((2:ℕ)*3^p.2)^q.1 = (2*3^q.2)^p.1 := by
    unfold seed at e
    exact_mod_cast e
  have he := congrArg (fun i => Nat.factorization i 2) en
  change Nat.factorization _ 2 = Nat.factorization _ 2 at he
  rw [twos,twos] at he
  rw [he] at e
  exact Prod.ext he.symm (seed_inj (pow_left_inj₀ (seed_pos _).le
    (seed_pos _).le hp.ne' |>.mp e))

lemma block_zero (p : Kind) (hp : 0 < p.1) : eval 0 (block p) = 1 := by
  simp [block,eval_mul,eval_pow,hp.ne']

lemma block_degree (p : Kind) (hp : 0 < p.1) : (block p).natDegree=p.1 := by
  have h : (C (seed p.2)*X^p.1 : Uni).natDegree=p.1 := by
    rw [natDegree_C_mul (seed_pos _).ne',natDegree_X_pow]
  rw [block,natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_one,h]; exact hp),h]

lemma block_divides (p : Kind) (n : ℕ) :
    block p ∣ C ((-seed p.2)^n)*X^(p.1*n)-1 := by
  have h := sub_dvd_pow_sub_pow (C (-seed p.2)*X^p.1) (1:Uni) n
  rw [one_pow,mul_pow,←map_pow,←pow_mul] at h
  refine dvd_trans (dvd_neg.mp ?_) h
  rw [map_neg,block]
  exact dvd_of_eq (by ring)

lemma block_coprime {p q : Kind} (hp : 0 < p.1) (hne : p≠q) :
    IsCoprime (block p) (block q) := by
  have h : block p ≠ 0 := ne_zero_of_natDegree_gt (hp.trans_eq (block_degree p hp).symm)
  apply isCoprime_of_dvd _ _ (fun e => h e.1)
  intro f hf _ a b
  have hn : (-seed p.2)^q.1 - (-seed q.2)^p.1 ≠ 0 := sub_ne_zero.mpr (fun e => hne (seed_power hp e))
  have ha := a.trans (block_divides p q.1)
  have hb := b.trans (block_divides q p.1)
  rw [mul_comm q.1 p.1] at hb
  have he : f ∣ C ((-seed p.2)^q.1 - (-seed q.2)^p.1) := by
    refine (dvd_sub (dvd_mul_of_dvd_left ha (C ((-seed q.2)^p.1)))
      (dvd_mul_of_dvd_left hb (C ((-seed p.2)^q.1)))).trans (dvd_of_eq ?_)
    rw [map_sub]
    ring
  exact hf (isUnit_of_dvd_unit he (isUnit_C.mpr hn.isUnit))

end D7.State

