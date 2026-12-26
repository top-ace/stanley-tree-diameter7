import D7.CumulantSymbol

/-! # Nonvanishing at the first possible order in the positive product -/
noncomputable section
open Polynomial
namespace D7.Symbol
open Trunk Pole Deck

def K (h : ℕ) (L : Row) : Laurent := (D h L).coeff L.card

lemma nat_head {p : Poly} {n : ℕ} {a : Laurent} (h : Head p n a) (m : ℕ) :
    Head ((m:Poly)*p) n ((m:Laurent)*a) := by
  simpa using h.scale (m:Laurent)

lemma invert (P Q R : Row → Poly) (head : P 0=1)
    (e : ∀ L, FD.conv P Q L=R L) (L : Row) :
    Q L = R L-((only L).map fun p => P p.1 * Q p.2).sum := by
  have z := e L
  rw [FD.conv,FD.parts,Multiset.map_cons,Multiset.sum_cons,head,one_mul] at z
  exact eq_sub_of_add_eq z

lemma equation (h : ℕ) (L : Row) : FD.conv (A h) (D h) L=(L.card:Poly)*A h L :=
  FD.equation (Machine.cut_reg model h) (Machine.cut_unit model h) L

lemma log_step (h : ℕ) (hp : 0<h) (L : Row) :
    Head (D h L) L.card (K h L) ∧
    K h L=(L.card:Laurent)*block h L-((only L).map fun p => block h p.1*K h p.2).sum := by
  induction L using Multiset.strongInductionOn with
  | _ L ih =>
    have z := invert (A h) (D h) (fun T => (T.card:Poly)*A h T) (cut_zero h) (equation h) L
    have t := head_sum L.card (S:=only L) (f:=fun p => A h p.1*D h p.2)
      (g:=fun p => block h p.1*K h p.2) (fun p a => by
        obtain ⟨b,ne⟩ := Multiset.mem_filter.mp a
        have ht : p.2<L := by
          rw [←Multiset.mem_antidiagonal.mp b]
          exact lt_add_of_pos_left _ (bot_lt_iff_ne_bot.mpr ne)
        rw [←FD.split_size b]
        exact (cut_head h hp _).mul (ih _ ht).1)
    have u := (nat_head (cut_head h hp L) L.card).sub t
    rw [←z] at u
    exact ⟨⟨u.1,rfl⟩,u.2⟩

theorem kernel : Laws K := by
  intro h hp L
  rw [FD.conv,FD.parts,Multiset.map_cons,Multiset.sum_cons,block_nil,one_mul,
    (log_step h hp L).2,nsmul_eq_mul,only,sub_add_cancel]

lemma selection (h : ℕ) (hp : 0<h) (L : Row) : Head (D h L) L.card (K h L) :=
  (log_step h hp L).1

lemma total_head {j : ℕ} {A : Bag} (v : Layer j A) :
    Head (FD.total A D) j (FD.total A K) := by
  apply head_sum
  intro a ha
  obtain ⟨p,_,e⟩ := v a ha
  rw [←e]
  exact selection _ p _

def Allowed (U : Bag) := ∀ a∈U, 0<a.1 ∧ valid a.2

lemma allowed (s : Side) : Allowed (bright s) := Machine.bright_valid s

lemma allowed_add {U V : Bag} (u : Allowed U) (v : Allowed V) : Allowed (U+V) :=
  fun a ha => (Multiset.mem_add.mp ha).elim (u a) (v a)

variable {U V : Bag} {j : ℕ}

lemma trace (u : Allowed U) (v : Allowed V) (j : ℕ) :
    Head (FD.delta (slice j U) (slice j V) D) j (FD.delta (slice j U) (slice j V) K) :=
  (total_head (slice_layer u j)).sub (total_head (slice_layer v j))

theorem first_nonzero (u : Allowed U) (v : Allowed V) (e : Good U V) (f : First j U V) :
    PowerSeries.X^j ∣ Machine.free model U-Machine.free model V ∧
    (PowerSeries.coeff j (Machine.free model U-Machine.free model V)).coeff j≠0 := by
  let _ := Pole.char0
  obtain ⟨a,b⟩ := Machine.free_first model f.1
  refine ⟨a,?_⟩
  have z := (trace u v j).2
  change (FD.delta (slice j U) (slice j V) (Machine.cumulant model)).coeff j=_ at z
  rw [←b,←map_natCast (C : Laurent →+* Poly),coeff_C_mul] at z
  intro bad
  rw [bad,mul_zero] at z
  exact Pole.nonzero kernel (allowed_add u v) e f z.symm

theorem free_injective (u : Allowed U) (v : Allowed V) (e : Good U V)
    (eq : Machine.free model U=Machine.free model V) : U=V := by
  by_contra ne
  obtain ⟨j,f⟩ := first_exists ne
  have r := (first_nonzero u v e f).2
  rw [eq,sub_self,map_zero,coeff_zero] at r
  exact r rfl

end D7.Symbol
