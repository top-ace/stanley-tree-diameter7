import D7.ShiftDetect

/-! # The marked-block polynomial and its shifts -/
noncomputable section
open Polynomial
namespace D7.Symbol
open Trunk Pole Machine

def unmark (h : ℕ) (c : Row) := openRow model h c * FD.inv1 (Machine.scalar (cut model h c))
def B (h : ℕ) := FD.top (unmark h)
def ask (d : ℕ) (V : Dual) := Hub.psi model.y (X^d*V)
def responseQ (h d : ℕ) (L : Row) := ask d (B h L)
def responseD (h d : ℕ) (L : Row) := ask d (marked model h L)

lemma sum_multiply {T : Type} [CommRing T] {α : Type} (p : T)
    (f : α → T) (S : Multiset α) :
    p*(S.map f).sum=(S.map (fun i => p*f i)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons i S ih => rw [Multiset.map_cons,Multiset.sum_cons,mul_add,ih,
      Multiset.map_cons,Multiset.sum_cons]

lemma unmark_eq (h : ℕ) (c : Row) : Machine.scalar (cut model h c)*unmark h c=openRow model h c := by
  rw [unmark,mul_left_comm,FD.mul_inv (scalar_unit model h c),mul_one]

lemma marked_eq (h : ℕ) (L : Row) : marked model h L=(X+C X)*B h L := by
  have e : attach model h=(fun c => PowerSeries.C (X+C X)*unmark h c) := by
    funext c
    rw [attach,meet,unmark,mul_assoc]
    simp [Hub.edgeVar,model]
  rw [marked,e,FD.top,FD.scalar,PowerSeries.coeff_C_mul]
  rfl

lemma unmark_top (h : ℕ) (hp : 0<h) (L : Row) :
    FD.conv (fun T => C (A h T)) (B h) L=
      root model h*(L.map (terminal model)).prod := by
  apply mul_left_cancel₀ (monic_X_add_C (X:Poly)).ne_zero
  have z := attach_equation model h L
  rw [index,max_eq_left hp,show Hub.edgeVar model.u=X+C X by simp [Hub.edgeVar,model]] at z
  rw [←z,FD.conv,FD.conv,sum_multiply]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro p _
  change (X+C X)*(C (A h p.1)*B h p.2)=C (A h p.1)*marked model h p.2
  rw [marked_eq]
  exact mul_left_comm (X+C (X:Poly)) (C (A h p.1)) (B h p.2)

lemma responseD_eq (h d : ℕ) (L : Row) :
    responseD h d L=responseQ h (d+1) L+X*responseQ h d L := by
  rw [responseD,marked_eq,responseQ,responseQ,ask,ask,ask,←Hub.scalar,←map_add,pow_succ]
  apply congrArg (Hub.psi model.y)
  ring

lemma responseQ_eq (h : ℕ) (hp : 0<h) (d : ℕ) (L : Row) :
    FD.conv (A h) (responseQ h d) L=response h d L := by
  rw [response,←unmark_top h hp,FD.conv,FD.conv,sum_multiply,map_multiset_sum,
    Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro p _
  simp only [Function.comp_apply,responseQ,ask]
  rw [mul_left_comm (X^d),Hub.scalar]

lemma normalized (h : ℕ) (c : Row) :
    Machine.read model.y (unmark h c)=1 := by
  have e := congrArg (Machine.read model.y) (unmark_eq h c)
  rw [Machine.read,linear_pull,←Machine.read] at e
  have t : cut model h c*Machine.read model.y (unmark h c)=cut model h c := e
  have f := congrArg (FD.inv1 (cut model h c) * ·) t
  rw [←mul_assoc,FD.inv_mul (cut_unit model h c),one_mul] at f
  exact f

lemma responseQ_zero (h : ℕ) {L : Row} (hne : L≠0) :
    responseQ h 0 L=0 := by
  have e := FD.top_lift (Hub.psi model.y).toAddMonoidHom (unmark h) L
  change FD.top (fun c => Machine.read model.y (unmark h c)) L=Hub.psi model.y (B h L) at e
  rw [responseQ,ask,pow_zero,one_mul,←e,show (fun c => Machine.read model.y (unmark h c))=
    (fun _ => 1) from funext (normalized h),FD.top]
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨c,rfl⟩ := Multiset.exists_cons_of_mem hi
  rw [FD.step,show FD.diff c (fun _ => (1:PowerSeries Poly)) (i ::ₘ 0)=
      FD.diff c (fun _ => (1:PowerSeries Poly)) 0 from rfl,sub_self,map_zero]

lemma no_mark (h : ℕ) {L : Row} (hne : L≠0) :
    Hub.psi model.y (marked model h L) = responseQ h 1 L := by
  have e := responseD_eq h 0 L
  rw [responseQ_zero h hne,mul_zero,add_zero,responseD,ask,pow_zero,one_mul] at e
  exact e

end D7.Symbol
