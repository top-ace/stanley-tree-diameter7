import D7.CumulantIsolate

/-! # Elimination of rows that contain their own root -/
noncomputable section
open scoped Classical
namespace D7.Pole
open Trunk Deck

def sumOn (A : Bag) (F : Tag → ℚ) := (A.map F).sum

lemma sum_at (A : Bag) (d : Tag) (v : ℚ) :
    sumOn A (fun a => if a=d then v else 0)=(A.count d:ℚ)*v := by
  induction A using Multiset.induction_on with
  | empty => simp [sumOn]
  | cons a A ih =>
    by_cases e : a=d
    · subst a
      simp [sumOn] at ih ⊢
      rw [ih];ring
    simp [sumOn,e,Ne.symm e] at ih ⊢
    exact ih

lemma sum_of (A : Bag) (F G : Tag → ℚ) (e : ∀ a∈A, F a=G a) :
    sumOn A F=sumOn A G := congrArg Multiset.sum (Multiset.map_congr rfl e)

lemma sum_add (A : Bag) (F G : Tag → ℚ) :
    sumOn A (fun a => F a+G a)=sumOn A F+sumOn A G := by rw [sumOn,Multiset.sum_map_add];rfl

structure Balance (j : ℕ) (K : ℕ → Row → Laurent) (A B : Bag) : Prop where
  len : 2≤j
  law : Laws K
  lay : Layer j (A+B)
  i : incidence A=incidence B
  eq : FD.total A K=FD.total B K

variable {j : ℕ} {K : ℕ → Row → Laurent} {A B : Bag} {d : Tag}

lemma Balance.probe (e : Balance j K A B) (q : Laurent →+ ℚ) (F : Tag → ℚ)
    (p : ∀ a∈A+B, q (K a.1 a.2)=F a) : sumOn A F=sumOn B F := by
  have t := congrArg q e.eq
  simp only [FD.total,map_multiset_sum,Multiset.map_map,Function.comp_def] at t
  exact (sum_of _ _ _ (fun a ha => (p a (Multiset.mem_add.mpr (Or.inl ha))).symm)).trans
    (t.trans (sum_of _ _ _ (fun a ha => p a (Multiset.mem_add.mpr (Or.inr ha)))))

lemma Balance.forbid (e : Balance j K A B) (hd : d ∈ A+B)
    (diff : ∀ a∈A+B, A.count a≠B.count a)
    (below : ∀ a∈A+B, Below d a) : False := by
  have u := e.probe (atom (expo d.1 d.2 d.2)) (fun a => if a=d then sign j else 0)
    (fun a ha => isolated e.law e.len (e.lay _ hd) (e.lay _ ha) (below a ha))
  rw [sum_at,sum_at] at u
  exact diff d hd (Nat.cast_injective (R:=ℚ)
    (mul_right_cancel₀ (sign_ne (by have := e.len;omega)) u))

def own (a : Tag) := a.2.count a.1

lemma Balance.clean (e : Balance j K A B)
    (diff : ∀ a∈A+B, A.count a≠B.count a) (hd : d ∈ A+B) : own d=0 := by
  by_contra bad
  obtain ⟨r,hr,max⟩ := Finset.exists_max_image (A+B).toFinset own
    ⟨d,Multiset.mem_toFinset.mpr hd⟩
  have hmem := Multiset.mem_toFinset.mp hr
  have rd := e.lay _ hmem
  have hs := max d (Multiset.mem_toFinset.mpr hd)
  apply e.forbid hmem diff
  intro a ha
  have k := max a (Multiset.mem_toFinset.mpr ha)
  unfold own at k hs bad
  rw [Below]
  split
  next eq => rw [eq] at k; exact k
  have bound := Multiset.count_le_card r.1 a.2
  have a1 := (e.lay _ ha).2.2
  have a2 := rd.2.2
  omega

lemma Balance.pure (e : Balance j K A B)
    (diff : ∀ a∈A+B, A.count a≠B.count a) (hd : d ∈ A+B) :
    ∃ s, (s,Multiset.replicate j d.1)∈A+B := by
  by_contra bad
  apply e.forbid hd diff
  intro a ha
  have z := e.clean diff ha
  unfold own at z
  rw [Below]
  split
  next eq => rw [eq] at z;omega
  have t := Multiset.count_le_card d.1 a.2
  have la := (e.lay a ha).2.2
  have ld := (e.lay d hd).2.2
  by_contra! hn
  have eq : a.2=Multiset.replicate j d.1 := Multiset.eq_replicate.mpr ⟨la,fun _ k =>
    (Multiset.count_eq_card.mp (show a.2.count d.1=a.2.card by omega) _ k).symm⟩
  exact bad ⟨a.1,(Prod.ext rfl eq : a=(a.1,Multiset.replicate j d.1)) ▸ ha⟩

end D7.Pole
