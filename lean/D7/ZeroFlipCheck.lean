import D7.ZeroFlipLead

/-!
# Detecting the exceptional contribution of an empty positive side

After removing the known common power of x, specialize z to three
and then set x to zero. At most one side can contribute a correction.
That contribution vanishes only when it vanishes identically.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

variable {K : Type} [CommRing K] (x z a : K)

def selectedMass (s : Trunk.Side) :=
  ((positive s).map fun p => z^p.1).prod *
    ((packet s).map fun p => terminalProd x z p.2).prod *
    ((zeroRows s).map fun c => x * terminalProd x z c + a).prod

def testMass (s t : Trunk.Side) :=
  x * (selectedMass x z a s * selectedMass x z a t) +
    (selectedMass x z a s * adjustment a t + adjustment a s * selectedMass x z a t)

def CleanSide (s : Trunk.Side) := ∀ w : ℚ, adjustment w s = 0

def CleanPair (s t : Trunk.Side) := CleanSide s ∧ CleanSide t

lemma clean_lit {s : Trunk.Side} (h : positive s ≠ 0) : CleanSide s := by
  intro a
  rw [adjustment,ite_eq_right h]

lemma selected_factor (x z a : ℚ) (s : Trunk.Side) :
    revOne x z a 0 s = x^(positive s).card * selectedMass x z a s := by
  rw [rev_one_zero,selectedMass,Multiset.prod_map_mul,Multiset.map_const',
    Multiset.prod_replicate]
  unfold terminalMass darkFactors darkMass
  ring

lemma adjustment_scale (s : Trunk.Side) : x^(positive s).card * adjustment a s = adjustment a s := by
  by_cases h : positive s=0
  · rw [h,Multiset.card_zero,pow_zero,one_mul]
  simp [adjustment,h]

variable {s t u v : Trunk.Side}

lemma mass_limit (x z a : ℚ) (hs : BarePair s t) (h : 2 ≤ countBright s t) :
    barPair x z a 0 s t = x^(countBright s t+1)*testMass x z a s t := by
  rw [pair_limit x z a hs h,selected_factor,selected_factor,testMass,countBright,pow_succ,pow_add]
  linear_combination -(x*x^(positive s).card*selectedMass x z a s)*adjustment_scale x a t -
    (x*x^(positive t).card*selectedMass x z a t)*adjustment_scale x a s

lemma mass_equation (m : Trunk.Match s t u v) (e : Aligned s t u v) (h : 2 ≤ countBright s t)
    (x z a : ℚ) (hx : x ≠ 0) (ha : (z-1)*a=1+x) :
    testMass x z a s t = testMass x z a u v := by
  have k := high_bare m e (by omega) x z a ha
  have hc := count_bright_eq m e
  rw [mass_limit _ _ _ e.left h,mass_limit _ _ _ e.right (h.trans_eq hc),hc] at k
  exact mul_left_cancel₀ (pow_ne_zero _ hx) k

def sampleMass (s t : Trunk.Side) : R := testMass X (C 3) (C (1/2)*(1+X)) s t

lemma mass_sample (x : ℚ) (s t : Trunk.Side) :
    eval x (sampleMass s t) = testMass x 3 ((1/2)*(1+x)) s t := by
  have e (s : Trunk.Side) :
      eval x (adjustment (C (1/2)*(1+X) : R) s) = adjustment ((1/2)*(1+x)) s := by
    unfold adjustment
    split_ifs <;> simp [eval_mul,eval_pow]
  simp only [sampleMass,testMass,eval_add,eval_mul,eval_X,e]
  unfold selectedMass terminalProd
  simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map]

lemma at_zero_match (m : Trunk.Match s t u v) (e : Aligned s t u v) (h : 2 ≤ countBright s t) :
    testMass 0 3 (1/2:ℚ) s t = testMass 0 3 (1/2:ℚ) u v := by
  have k : sampleMass s t = sampleMass u v := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro x hx
    change 0 < x at hx
    change eval x _ = eval x _
    rw [mass_sample,mass_sample]
    exact mass_equation m e h _ _ _ hx.ne' (by ring)
  simpa only [mass_sample,add_zero,mul_one] using congrArg (eval 0) k

lemma mass_zero_pos (s : Trunk.Side) : 0 < selectedMass 0 3 (1/2:ℚ) s := by
  unfold selectedMass
  apply mul_pos
  · apply mul_pos
    · exact rational_prod_pos _ _ (by intros;positivity)
    exact rational_prod_pos _ _ (by intros;simp [terminalProd])
  exact rational_prod_pos _ _ (by intros;norm_num)

lemma clean_test {s : Trunk.Side} (h : adjustment (1/2:ℚ) s = 0) : CleanSide s := by
  by_cases h₁ : positive s=0
  · rw [adjustment,ite_eq_left h₁] at h
    by_cases h₂ : effective s=0
    · rw [ite_eq_left h₂] at h
      have e : ((1/2:ℚ)^(zeroRows s).card)^2 = (1/2:ℚ)^2 := by
        rw [eq_neg_of_add_eq_zero_left h,neg_sq,mul_pow,←pow_mul,mul_comm (zeroRows s).card,
          pow_mul]
        norm_num
      have k : (zeroRows s).card = 1 := by
        have w : (1/2:ℚ)^((zeroRows s).card*2) = (1/2:ℚ)^2 := by rwa [pow_mul]
        have q := (pow_right_strictAnti₀ (by norm_num : (0:ℚ)<1/2) (by norm_num)).injective w
        omega
      intro a
      simp [adjustment,h₁,h₂,k]
    rw [ite_eq_right h₂,zero_add] at h
    exact (mul_ne_zero (by norm_num : (1/2:ℚ) ≠ 0) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h).elim
  exact clean_lit h₁

lemma clean_converse (hc : 2 ≤ countBright s t)
    (h : testMass 0 3 (1/2:ℚ) s t = 0) : CleanPair s t := by
  rw [testMass,zero_mul,zero_add] at h
  by_cases hs : positive s = 0
  · have ht : positive t ≠ 0 := by
      intro k
      simp [countBright,hs,k] at hc
    have clean := clean_lit ht
    rw [clean _,mul_zero,zero_add] at h
    exact ⟨clean_test ((mul_eq_zero.mp h).resolve_right (mass_zero_pos t).ne'),clean⟩
  have clean := clean_lit hs
  rw [clean _,zero_mul,add_zero] at h
  exact ⟨clean,clean_test ((mul_eq_zero.mp h).resolve_left (mass_zero_pos s).ne')⟩

lemma clean_transfer (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (h : 2 ≤ countBright s t) (hp : CleanPair s t) : CleanPair u v := by
  apply clean_converse (h.trans_eq (count_bright_eq m e))
  rw [← at_zero_match m e h,testMass,hp.1 _,hp.2 _]
  ring

end D7.Zero
