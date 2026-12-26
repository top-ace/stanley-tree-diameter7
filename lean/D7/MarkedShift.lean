import D7.MarkedAppend

/-! # Exact top coefficients of shifted marked terms -/
noncomputable section
open Polynomial
namespace D7.Symbol
open Trunk Pole Machine Deck

def R (i h : ℕ) (L : Row) : Laurent := (responseQ h i L).coeff L.card

lemma quotient_head (h : ℕ) (hp : 0<h) (d : ℕ) (L : Row) :
    Head (responseQ h d L) L.card (R d h L) := by
  induction L using Multiset.strongInductionOn with
  | _ L ih =>
    have z := invert (A h) (responseQ h d) (response h d) (cut_zero h) (responseQ_eq h hp d) L
    have t := head_sum L.card (S:=only L) (f:=fun p => A h p.1*responseQ h d p.2)
      (g:=fun p => block h p.1*R d h p.2) (fun p a => by
        obtain ⟨b,ne⟩ := Multiset.mem_filter.mp a
        have ht : p.2<L := by
          rw [←Multiset.mem_antidiagonal.mp b]
          exact lt_add_of_pos_left _ (bot_lt_iff_ne_bot.mpr ne)
        rw [←FD.split_size b]
        exact (cut_head h hp _).mul (ih _ ht))
    have u := (response_head h hp d L).sub t
    rw [←z] at u
    exact ⟨u.1,rfl⟩

lemma marked_head (h : ℕ) (hp : 0<h) (d : ℕ) (L : Row) :
    Head (responseD h d L) (L.card+1) (R d h L) := by
  rw [responseD_eq]
  simpa only [zero_add] using
    (quotient_head h hp (d+1) L).next.add (quotient_head h hp d L).shift

lemma zero_head (h : ℕ) (hp : 0<h) {L : Row} (l : L≠0) :
    Head (Hub.psi model.y (marked model h L)) L.card (R 1 h L) := by
  rw [no_mark h l]
  exact quotient_head h hp _ _

lemma append_K (h : ℕ) (hp : 0<h) (i : ℕ) (L : Row) :
    K h (i ::ₘ L)=(L.card+1:Laurent)*(b i*R i h L) := by
  rw [K,append,Multiset.card_cons,show (L.card+1:Poly)=C (L.card+1:Laurent) by simp,
    show model.b i=C (b i) from rfl,coeff_C_mul,coeff_C_mul,(marked_head h hp i L).2]

variable {U V : Bag} {j : ℕ}

lemma shift_sum (u : Layer j U) (i : ℕ) :
    FD.total U (fun h L => K h (i ::ₘ L)) =
      ((j+1:Laurent)*b i)*FD.total U (R i) := by
  rw [←FD.total_scale]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro a ha
  obtain ⟨p,_,l⟩ := u _ ha
  change K a.1 (i ::ₘ a.2) = _ * R i a.1 a.2
  rw [append_K _ p,l,mul_assoc]

theorem shifted_ne (u : Layer j U) (v : Layer j V) (ne : U≠V)
    (hj : 0<j) {i : ℕ} (hi : 0 < i) : FD.delta U V (R i)≠0 := by
  intro e
  apply ne
  apply append_injective kernel hi _ hj
  · rw [shift_sum u,shift_sum v,sub_eq_zero.mp e]
  intro a ha
  exact (Multiset.mem_add.mp ha).elim (u a) (v a)

theorem selected_ne (u : Allowed U) (v : Allowed V) (first : First j U V) (hj : 0<j)
    {i : ℕ} (hi : 0 < i) : FD.delta (slice j U) (slice j V) (R i)≠0 :=
  shifted_ne (slice_layer u j) (slice_layer v j) first.2 hj hi

end D7.Symbol
