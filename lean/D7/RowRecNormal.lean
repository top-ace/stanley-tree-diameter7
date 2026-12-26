import D7.RowRecDegree

/-!
# Normalized first differences

The coefficient array records the Newton scalar as well as the changing
power sum. An all-orders match forces equality of the actual input.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def scalar (k : ℕ) : ℚ := (-1:ℚ)^(k-1)/(k:ℚ)

def entries (z : ℕ → ℚ) (A B : Side) (k p : ℕ) :=
  scalar k * change z A B k p

lemma scalar_ne {k : ℕ} (hk : 0<k) : scalar k≠0 :=
  div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Nat.cast_ne_zero.mpr hk.ne')

lemma column_scalar (L : Multiset ℕ) (k : ℕ) (f : ℕ → ℚ) (a : ℚ) :
    column L k (fun p => a*f p) = C a * column L k f := by
  simp only [column,map_mul,Finset.mul_sum,mul_assoc]

variable {z : ℕ → ℚ} {A B : Side} {k : ℕ}

lemma entries_support (same : profile A=profile B) (low : earlier z A B k) :
    supported (profile A) k (entries z A B k) := by
  intro p lt
  rw [entries,short_change same low lt,mul_zero]

lemma normalized_jet (same : profile A=profile B) (hk : 0<k) (low : earlier z A B k) :
    jet k (input z A-input z B)=column (profile A) k (entries z A B k) := by
  change jet k (delta z A B) = column (profile A) k (fun p => scalar k * change z A B k p)
  rw [column_scalar]
  apply mul_left_cancel₀ (C_eq_zero.not.mpr (Nat.cast_ne_zero.mpr hk.ne') :
    (C (k:ℚ) : Poly) ≠ 0)
  rw [first_column same hk low,←mul_assoc,←map_mul,scalar,mul_div_cancel₀ _
    (Nat.cast_ne_zero.mpr hk.ne')]
  rfl

lemma jet_before (same : profile A=profile B) (low : earlier z A B k) :
    Before k (input z A-input z B) := jet_earlier same low

def First (z : ℕ → ℚ) (A B : Side) (k : ℕ) : Prop :=
  0<k ∧ earlier z A B k ∧ ∃ p, change z A B k p≠0

lemma input_diff (same : profile A=profile B) (ne : input z A ≠ input z B) :
    ∃ k, First z A B k := by
  classical
  have he : ∃ k, 0<k ∧ ∃ p, change z A B k p ≠ 0 := by
    by_contra! h
    apply ne
    ext i j
    have low : earlier z A B (j+1) := fun k hk _ => h k hk
    have hj := jet_before same low j (by omega)
    have hc := congrArg (fun P : Poly => P.coeff i) hj
    rw [jet_coeff,coeff_sub,coeff_sub,coeff_zero] at hc
    exact sub_eq_zero.mp hc
  refine ⟨Nat.find he,(Nat.find_spec he).1,?_,(Nat.find_spec he).2⟩
  intro j hj lt p
  by_contra ne
  exact (Nat.find_min he lt) ⟨hj,p,ne⟩

def Mixed (L : Multiset ℕ) : Prop :=
  (∀ p, L.count p < L.card) ∧ ∃ p, 1<L.count p

lemma Mixed.pos {L : Multiset ℕ} (h : Mixed L) : 0<L.card :=
  lt_of_le_of_lt (Nat.zero_le _) (h.1 0)

theorem mixed_injective {L : Multiset ℕ} (mix : Mixed L) {f : ℕ → ℚ}
    (hk : 0<k) (hs : supported L k f) (h : (column L k f).divX = 0) :
    ∀ p, f p=0 := by
  rcases lt_or_ge k L.card with lt|ge
  · apply column_injective hs _ h
    by_cases e : k=1
    · exact Or.inr ⟨e,mix.2⟩
    · exact Or.inl ⟨by omega,lt⟩
  · exact fun p => hs _ ((mix.1 p).trans_le ge)

theorem first_visible (same : profile A=profile B) (mix : Mixed (profile A))
    (first : First z A B k) :
    (column (profile A) k (entries z A B k)).divX ≠ 0 := by
  obtain ⟨hk,low,p,hp⟩ := first
  exact fun h => mul_ne_zero (scalar_ne hk) hp
    (mixed_injective mix hk (entries_support same low) h p)

lemma match_all (same : profile A=profile B)
    (eq : ∀ k, 0<k → ∀ p, change z A B k p=0) : input z A=input z B := by
  by_contra ne
  obtain ⟨k,hk,_,p,hp⟩ := input_diff same ne
  exact hp (eq k hk p)

end D7.RowRec
