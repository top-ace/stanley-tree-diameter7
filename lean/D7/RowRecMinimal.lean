import D7.RowRecInverse

/-!
# The minimal-support obstruction for different profiles

At a size used more than h times on both sides the normalized combined
constant must vanish, contradicting the inverse-moment sign lemma.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

variable {L M : Multiset ℕ} {h p : ℕ} {f g : Vector} {F G : Directions}

lemma extra_zero (hp : h<L.count p) (f : Vector) :
    eval (-(p:ℚ)) (column L h f)=0 := by
  have hm := Multiset.count_pos.mp (lt_of_le_of_lt (Nat.zero_le h) hp)
  rw [read_root h f hm,kernel,eval_mul,eval_pow,lin_zero,zero_pow (Nat.sub_pos_of_lt hp).ne',
    zero_mul,mul_zero]

lemma extra_base (hp : h<L.count p) : eval (-(p:ℚ)) (base L)=0 :=
  at_root ((dvd_pow_self _ (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le h) hp))).trans factor_dvd)

lemma Relation.extra_value (r : Relation L M h f g) (s : Sizes L M h)
    (hp : h<L.count p) (hq : h<M.count p) :
    eval 0 (column (L+M) h (f+g))=0 := by
  have h₀ := congrArg (eval (-(p:ℚ))) (cross_clear r.cross)
  rw [r.combined s.pos,eval_add,eval_mul,eval_mul]
  simp only [eval_add,eval_sub,eval_mul,eval_C,extra_zero hp,extra_zero hq,
    extra_base hp,extra_base hq,zero_sub,neg_mul_neg] at h₀
  exact h₀

lemma Relation.extra_fraction (r : Relation L M h f g) (s : Sizes L M h)
    (hp : h<L.count p) (hq : h<M.count p) : fractions (L+M) h (f+g) 0=0 := by
  have pos : ∀ q ∈ L+M, 0<q := by
    intro q hm
    exact (Multiset.mem_add.mp hm).elim (s.left q) (s.right q)
  have reg : regular (L+M) 0 := fun q hm => by rw [zero_add]; exact (Nat.cast_pos.mpr (pos q hm)).ne'
  have he := r.extra_value s hp hq
  rw [column_eval _ _ _ r.support _ reg] at he
  exact (mul_eq_zero.mp he).resolve_left (base_at_zero pos)

lemma Family.active_direction (e : Family L M h F G) :
    ∃ z, (active (L+M) (F z+G z)).Nonempty := by
  obtain ⟨z,p,hp⟩ := e.nonzero
  refine ⟨z,?_⟩
  by_contra empty
  have zero : F z+G z=0 := by
    funext q
    by_contra hn
    have hm : h≤(L+M).count q := le_of_not_gt fun lt => hn ((e.valid z).support q lt)
    exact empty ⟨q,active_mem.mpr ⟨Multiset.count_pos.mp (e.sizes.pos.trans_le hm),hn⟩⟩
  obtain ⟨hf,hg⟩ := Relation.separate e.sizes (e.valid z) zero
  exact hp.elim (fun ne => ne (congrFun hf p)) (fun ne => ne (congrFun hg p))

lemma active_le_moving (K : Multiset ℕ) (F G : Directions) (z : Vector) :
    (active K (F z+G z)).card ≤ (moving K (F+G)).card := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hm,hn⟩ := active_mem.mp hp
  exact moving_mem.mpr ⟨hm,z,hn⟩

theorem Family.no_extra (e : Family L M h F G)
    (count : (moving (L+M) (F+G)).card ≤ L.card-h+1)
    (p : ℕ) : L.count p ≤ h ∨ M.count p ≤ h := by
  by_contra! high
  obtain ⟨z,hz⟩ := e.active_direction
  have pos : ∀ q ∈ L+M, 0<q :=
    fun q hm => (Multiset.mem_add.mp hm).elim (e.sizes.left q) (e.sizes.right q)
  have small := (active_le_moving (L+M) F G z).trans count
  have mom := Relation.moments e.sizes (e.valid z)
  exact inverse_nonzero (L+M) (F z+G z) hz pos
    (fun i hi => mom i (by omega)) h e.sizes.pos ((e.valid z).extra_fraction e.sizes high.1 high.2)

theorem DifferentData.no_extra {A B U V : Side} (e : DifferentData A B U V)
    (o : ChangeOrder A B U V h)
    (count : (moving (profile A+profile B) (differences A U h+differences B V h)).card =
      A.card-h+1) (p : ℕ) : (group A p).card ≤ h ∨ (group B p).card ≤ h := by
  rw [group_card,group_card]
  exact (e.family o).no_extra (by rw [count,profile_card]) p

end D7.RowRec
