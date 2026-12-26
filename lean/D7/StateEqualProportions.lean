import D7.StateProportions

/-!
# Unmerged projective data suffice at all widths simultaneously

Take a largest changed row and a different row sharing its monic
record. An extreme reciprocal gives a label appearing exactly once
in one of these two rows. Its projective partner therefore has at
least the same width, forcing equality by maximality.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open RowRec (form curve merge N)

variable {c d : Row} {A B : Multiset Row}

lemma prop_coeff (c : Row) (i : ℕ) :
    (proportion c).coeff i = (c.card:ℚ)⁻¹*(c.count i:ℚ) := by
  rw [proportion,coeff_C_mul,RowRec.form_coeff]

lemma prop_cross (h : proportion c = proportion d) (hc : 0<c.card) (hd : 0<d.card)
    (i : ℕ) : d.card*c.count i = c.card*d.count i := by
  have he := congrArg (fun p : Uni => p.coeff i) h
  rw [prop_coeff,prop_coeff] at he
  have a : (c.card:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have b : (d.card:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp at he
  rw [mul_comm d.card]
  exact_mod_cast he

lemma prop_unique (h : proportion c = proportion d) (hc : 0<c.card) (hd : 0<d.card)
    {i : ℕ} (hi : c.count i=1) (le : d.card≤c.card) : c=d := by
  have e := prop_cross h hc hd i
  rw [hi,mul_one] at e
  have hk : 0 < d.count i := Nat.pos_of_ne_zero fun k => by rw [k,mul_zero] at e; omega
  have eq := le.antisymm (e.symm ▸ Nat.le_mul_of_pos_right _ hk)
  apply Multiset.ext.mpr
  intro j
  have v := prop_cross h hc hd j
  rw [eq] at v
  exact Nat.eq_of_mul_eq_mul_left hc v

lemma residual_valid (h : ∀ c ∈ A+B, validRow c) :
    ∀ c ∈ (A-B)+(B-A), validRow c :=
  fun _ hc => h _ (Multiset.mem_of_le
    (add_le_add (Multiset.sub_le_self _ _) (Multiset.sub_le_self _ _)) hc)

theorem prop_recover (h : ∀ c ∈ A+B, validRow c)
    (e : A.map N=B.map N) (f : A.map proportion=B.map proportion) : A=B := by
  by_contra ne
  let T := (A-B)+(B-A)
  have hv : ∀ c ∈ T, validRow c := residual_valid h
  obtain ⟨c,hc,hm⟩ := Multiset.exists_max_image Multiset.card (RowRec.residual_nonempty ne)
  obtain ⟨d,hd,hn,he⟩ := RowRec.partner e hc
  have hc' := (hv c hc).1
  have hd' := (hv d hd).1
  have k : c.card = d.card := by
    simpa only [N_size] using congrArg Polynomial.natDegree he
  have excl (a : Row) (ha : a ∈ T) (heq : a.card=c.card) (i : ℕ) (hi : a.count i=1) :
      False := by
    obtain ⟨b,hb,ne,e⟩ := RowRec.partner f ha
    exact ne (prop_unique e (hv _ ha).1 (hv _ hb).1 hi ((hm b hb).trans_eq heq.symm))
  rcases Lock.separated he hn (Multiset.card_pos.mp hc') (Multiset.card_pos.mp hd') with
    ⟨i,h₁,_⟩|⟨i,h₁,_⟩
  · exact excl c hc rfl i h₁
  exact excl d hd k.symm i h₁

lemma collapse_same (a : ℕ) : collapsed a a = proportion := by
  funext c
  have h : merge a a c = c := by
    unfold merge
    apply (Multiset.map_congr rfl _).trans (Multiset.map_id' c)
    intro i _
    split <;> simp_all
  rw [collapsed,h]

variable {s t u w : Side}

theorem same_head_dark (m : Match s t u w) (h : bothLit s t)
    (a : Trunk.leaves s=Trunk.leaves t) (b : Trunk.leaves s=Trunk.leaves u)
    (d : Trunk.leaves s=Trunk.leaves w)
    (e : (zeroRows s+zeroRows t).map N = (zeroRows u+zeroRows w).map N) :
    zeroRows s+zeroRows t = zeroRows u+zeroRows w := by
  have p := collapsed_rows m h (Trunk.leaves s) (Trunk.leaves s)
    (.inl rfl) (.inl a.symm) (.inl b.symm) (.inl d.symm)
  rw [collapse_same] at p
  exact prop_recover (fun _ hc => (Multiset.mem_add.mp hc).elim
    (valid_joint s t _) (valid_joint u w _)) e p

end D7.State
