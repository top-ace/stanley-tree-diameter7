import D7.MarkedQuotient

/-! # Appending a terminal and the Euler logarithmic derivative -/
noncomputable section
open PowerSeries
namespace D7.Symbol
open Trunk Machine

def extra (h i : ℕ) (c : Row) :=
  C (model.b i) * Machine.read model.y (C (Polynomial.X^i)*attach model h c)

lemma extra_reg (h i : ℕ) : FD.Regular (extra h i) :=
  (((attach_reg model h).scale (C (Polynomial.X^i))).transport
    (Hub.psi model.y).toAddMonoidHom).scale (C (model.b i))

lemma extra_top (h i : ℕ) (L : Row) :
    FD.top (extra h i) L=model.b i*responseD h i L := by
  unfold extra Machine.read
  rw [FD.top,FD.scalar,coeff_C_mul]
  change model.b i*FD.top (fun c => FD.lift (Hub.psi model.y).toAddMonoidHom
    (C (Polynomial.X^i)*attach model h c)) L=_
  rw [FD.top_lift,FD.top,FD.scalar,coeff_C_mul]
  rfl

lemma read_scalar (p : PowerSeries Dual) (a : PowerSeries Poly) :
    Machine.read model.y (Machine.scalar a*p)=a*Machine.read model.y p := linear_pull _ _ _

lemma open_cons (h i : ℕ) (c : Row) : openRow model h (i ::ₘ c)=
    openRow model h c+X*C (terminal model i)*openRow model h c := by
  simp only [openRow,FD.chain,Multiset.map_cons,Multiset.prod_cons,FD.linear]
  ring

lemma terminal_change (h i : ℕ) (c : Row) :
    X*C (terminal model i)*openRow model h c=
    Machine.scalar (cut model h c * (X*C (model.b i)))*
      (C (Polynomial.X^i)*attach model h c) := by
  rw [map_mul Machine.scalar,map_mul Machine.scalar,
    show Machine.scalar (X:PowerSeries Poly)=X from PowerSeries.map_X _,
    show Machine.scalar (C (model.b i))=C (Polynomial.C (model.b i)) from PowerSeries.map_C _ _,
    ←mul_assoc,←mul_assoc]
  rw [terminal,root,map_mul C,map_mul C]
  have e := attach_eq model h c
  rw [meet] at e
  linear_combination -(X*C (Polynomial.C (model.b i))*C (Polynomial.X^i))*e

lemma cut_cons (h i : ℕ) (c : Row) :
    cut model h (i ::ₘ c)=cut model h c*FD.join (extra h i) c := by
  rw [cut,open_cons,map_add,terminal_change,read_scalar,FD.join,extra,←cut]
  ring

lemma append (h i : ℕ) (L : Row) :
    D h (i ::ₘ L)=(L.card+1:Poly)*(model.b i*responseD h i L) := by
  have e : (fun c => FD.D (cut model h (i ::ₘ c))-FD.D (cut model h c))=
      (fun c => X*FD.rate (extra h i) c) := by
    funext c
    rw [cut_cons,FD.D_mul (cut_unit model h c) (FD.join_unit (extra h i) c),
      FD.join_D,add_sub_cancel_left]
  rw [D,cumulant,FD.top,FD.extension,e,FD.scalar,Multiset.card_cons,mul_comm X,←pow_one X,
    coeff_mul_X_pow]
  exact (FD.rate_top (extra_reg h i) L).trans (by rw [extra_top])

end D7.Symbol
