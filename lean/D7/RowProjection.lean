import D7.PrimitiveRow

/-!
# A shared maximal deleted-constant record suffices on one side

Project the label coordinates in the direction of two candidate rows.
Once the projected products share a root their missing constant is fixed.
A simple label makes the projected equality integral, so the support
of each discrepant pair contains a whole copy of one of the two rows.
-/
noncomputable section
open Polynomial
namespace D7.Lock
open RowRec

def project (c d : Row) (i j : ℕ) :=
  curve j - if j=i then form curve c - form curve d else 0

lemma projection (c d : Row) (i : ℕ) (a : Row) :
    form (project c d i) a =
      form curve a - C (a.count i:ℚ) * (form curve c - form curve d) := by
  induction a using Multiset.induction_on with
  | empty => simp [form]
  | cons j a ih =>
    rw [form,Multiset.map_cons,Multiset.sum_cons,←form,ih,Multiset.count_cons,project]
    simp only [form,Multiset.map_cons,Multiset.sum_cons]
    by_cases he : j=i
    · subst j
      simp
      ring
    simp [he,Ne.symm he]
    ring

lemma project_pair {c d : Row} {i : ℕ} (hc : c.count i=1) (hd : d.count i=0) :
    form (project c d i) c=form (project c d i) d := by
  rw [projection,projection,hc,hd]
  simp

lemma project_lower {a b c d : Row} {i : ℕ} (disj : ∀ j ∈ c, j ∉ d)
    (e : form (project c d i) a=form (project c d i) b) (lt : b.count i<a.count i) :
    c ≤ a := by
  apply Multiset.le_iff_count.mpr
  intro j
  by_cases hj : j ∈ c
  · rw [projection,projection] at e
    have a₁ := congrArg (fun f : Poly => f.coeff j) e
    simp only [coeff_sub,coeff_C_mul,form_coeff,Multiset.count_eq_zero.mpr (disj j hj),
      Nat.cast_zero,sub_zero] at a₁
    have h : (b.count i:ℚ)+1 ≤ a.count i := by exact_mod_cast lt
    have b₀ : 0 ≤ (b.count j:ℚ) := by positivity
    have c₀ : 0 ≤ (c.count j:ℚ) := by positivity
    have g : (c.count j:ℚ) ≤ a.count j := by nlinarith
    exact_mod_cast g
  simp [Multiset.count_eq_zero.mpr hj]

lemma meet {A B : Side} {c d : Row} (hc : c ∈ A) (hd : d ∈ B) (x : ℕ → Poly)
    (he : form x c=form x d) (eq : G labels A=G labels B) :
    A.map (form x)=B.map (form x) := by
  have hg : G x A=G x B := by rw [←labels_G,←labels_G,eq]
  obtain ⟨w,hw⟩ := (G_iff x A B).mp hg
  have hv := congrArg (eval (-(form x c))) hw
  obtain ⟨a,rfl⟩ := Multiset.exists_cons_of_mem hc
  obtain ⟨b,rfl⟩ := Multiset.exists_cons_of_mem hd
  simp [full,product_cons,he] at hv
  have hz : w=0 := by simpa [eq_comm] using hv
  rw [hz,map_zero] at hw
  exact product_injective (sub_eq_zero.mp hw)

lemma sum_tag (s : Side) : (s.map (form curve)).sum=form curve s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [form]
  | cons c s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,ih]
    simp [form]

lemma sum_of_G {A B : Side} (hs : A.card=B.card) (ha : 2≤A.card)
    (eq : G labels A=G labels B) : A.sum=B.sum := by
  have hg : G curve A=G curve B := by rw [←labels_G,←labels_G,eq]
  have h := (G_elementary curve hs).mp hg 1 ha
  simp only [Multiset.esymm,Multiset.powersetCard_one,Multiset.map_map,Function.comp_def,
    Multiset.prod_singleton] at h
  apply curve_injective
  rw [←sum_tag,←sum_tag]
  exact h

lemma no_intersection {A B : Side} (ne : A≠B) (he : G labels A=G labels B)
    {c : Row} (hc : c ∈ A) : c ∉ B := by
  intro hd
  exact ne (Multiset.map_injective curve_injective (meet hc hd curve rfl he))

lemma mem_sum {i : ℕ} (B : Side) (h : i ∈ B.sum) : ∃ b ∈ B, i ∈ b := by
  induction B using Multiset.induction_on with
  | empty => simp at h
  | cons b B ih =>
    rw [Multiset.sum_cons,Multiset.mem_add] at h
    rcases h with h|h
    · exact ⟨b,Multiset.mem_cons_self _ _,h⟩
    obtain ⟨c,hc,k⟩ := ih h
    exact ⟨c,Multiset.mem_cons_of_mem hc,k⟩

theorem force {A B : Side} {c d : Row} {i : ℕ} (hc : c ∈ A) (hd : d ∈ B)
    (maxA : ∀ a ∈ A, a.card ≤ c.card) (maxB : ∀ b ∈ B, b.card ≤ c.card)
    (hs : A.card=B.card) (ha : 2≤A.card)
    (eq : G labels A=G labels B) (disj : ∀ j ∈ c, j ∉ d)
    (hi : c.count i=1) (hn : d.count i=0) : A=B := by
  by_contra ne
  have p := meet hc hd _ (project_pair hi hn) eq
  have hm : i ∈ B.sum := by
    rw [←sum_of_G hs ha eq]
    obtain ⟨x,hx⟩ := Multiset.exists_cons_of_mem hc
    rw [hx,Multiset.sum_cons]
    exact Multiset.mem_add.mpr (.inl (Multiset.count_pos.mp (by omega)))
  obtain ⟨b,hb,hbi⟩ := mem_sum B hm
  have hk : form (project c d i) b ∈ A.map (form (project c d i)) := by
    rw [p]
    exact Multiset.mem_map.mpr ⟨b,hb,rfl⟩
  obtain ⟨a,h₁,h₂⟩ := Multiset.mem_map.mp hk
  rcases lt_trichotomy (a.count i) (b.count i) with l|l|l
  · have e := Multiset.eq_of_le_of_card_le (project_lower disj h₂.symm l) (maxB b hb)
    exact no_intersection ne eq hc (e.symm ▸ hb)
  · rw [projection,projection,l] at h₂
    have e := curve_injective (sub_left_inj.mp h₂)
    exact no_intersection ne eq h₁ (e.symm ▸ hb)
  · have e := Multiset.eq_of_le_of_card_le (project_lower disj h₂ l) (maxA a h₁)
    have hpos := Multiset.count_pos.mpr hbi
    rw [←e,hi] at l
    omega

/-- A single overlap of the deleted-constant records at the largest
size removes the constant ambiguity in the whole side. -/
theorem overlap {A B : Side} {c d : Row} (hc : c ∈ A) (hd : d ∈ B)
    (maxA : ∀ a ∈ A, a.card ≤ c.card) (maxB : ∀ b ∈ B, b.card ≤ d.card)
    (sz : c.card=d.card) (hp : 0<c.card)
    (hs : A.card=B.card) (ha : 2≤A.card)
    (eq : G labels A=G labels B) (shared : N c=N d) : A=B := by
  by_cases e : c=d
  · subst d
    exact Multiset.map_injective curve_injective (meet hc hd curve rfl eq)
  have disj (i : ℕ) (hi : i ∈ c) (hj : i ∈ d) := e (shared_root shared hi hj)
  have pp := hp
  rw [sz] at pp
  rcases separated shared e (Multiset.card_pos.mp hp) (Multiset.card_pos.mp pp) with
    ⟨i,h,k⟩ | ⟨i,h,k⟩
  · exact force hc hd maxA (fun b hb => (maxB b hb).trans_eq sz.symm) hs ha eq disj h k
  exact (force hd hc maxB (fun a h => (maxA a h).trans_eq sz) hs.symm (ha.trans_eq hs)
    eq.symm (fun i hi hj => disj i hj hi) h k).symm

end D7.Lock
