import D7.Relabel
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Multiset

/-!
# Ordinary component monomials, with or without the forest sign

We work in the polynomial ring on formal power sums. The signed form
uses the tree sign determined by the number of components. The
inclusion-exclusion identification with proper colourings is a separate
step in the manuscript.
-/

noncomputable section
open scoped Classical
open SimpleGraph MvPolynomial
namespace D7.Power
open D7.Cuts D7.Edges D7.Graph

abbrev Ring := MvPolynomial ℕ ℤ

def term (parts : Part) : Ring := (parts.map MvPolynomial.X).prod

lemma term_eq (parts : Part) :
    term parts = monomial (Multiset.toFinsupp parts) 1 := by
  induction parts using Multiset.induction_on with
  | empty => simp [term,monomial_zero']
  | cons i s ih =>
    rw [term, Multiset.map_cons, Multiset.prod_cons, ← term, ih, MvPolynomial.X,
      monomial_mul_monomial,one_mul,←Multiset.singleton_add, map_add,Multiset.toFinsupp_singleton]

def encode (w : Part → ℤ) : Data →+ Ring where
  toFun d := (d.map fun p => MvPolynomial.C (w p) * term p).sum
  map_zero' := by simp
  map_add' := by simp

theorem multiplicity (d : Data) (w : Part → ℤ) (p : Part) :
    (encode w d).coeff (Multiset.toFinsupp p) = (d.count p : ℤ) * w p := by
  induction d using Multiset.induction_on with
  | empty => simp
  | cons q d ih =>
    have e : encode w (q ::ₘ d) = MvPolynomial.C (w q) * term q + encode w d := by
      simp [encode]
    rw [e,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ih,term_eq,C_mul_monomial,mul_one,coeff_monomial,
      Multiset.count_cons]
    simp only [AddEquiv.apply_eq_iff_eq]
    by_cases h : q=p
    · subst q
      simp
      ring
    · simp [h,Ne.symm h]

def signs (n : ℕ) (p : Part) : ℤ := (-1)^(n-p.card)

theorem no_sign_loss {d e : Data} {m n : ℕ}
    (h : encode (signs m) d = encode (signs n) e) : d=e := by
  apply Multiset.ext.mpr
  intro p
  have eq := congrArg (fun f : Ring => f.coeff (Multiset.toFinsupp p)) h
  change (encode _ d).coeff _ = (encode _ e).coeff _ at eq
  rw [multiplicity,multiplicity] at eq
  simpa [signs,Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs eq

theorem no_loss : Function.Injective (encode (fun _ => 1)) := by
  intro d e h
  apply Multiset.ext.mpr
  intro p
  have eq := congrArg (fun f : Ring => f.coeff (Multiset.toFinsupp p)) h
  simpa only [multiplicity, mul_one, Int.natCast_inj] using eq

variable {A B : Type} [Fintype A] [Fintype B] (G : SimpleGraph A) (H : SimpleGraph B)

def ordinary : Ring := ∑ S : Span G, term (profile S.1)
def signed : Ring :=
  ∑ S : Span G, MvPolynomial.C (signs (Fintype.card A) (profile S.1)) * term (profile S.1)

lemma encoded (w : Part → ℤ) : encode w (invariant G) =
    ∑ S : Span G, MvPolynomial.C (w (profile S.1)) * term (profile S.1) := by
  unfold invariant
  rw [map_sum]
  simp [encode]

lemma unsigned_read : encode (fun _ => 1) (invariant G) = ordinary G := by
  simpa [ordinary] using encoded G (fun _ => 1)

lemma signed_read : encode (signs (Fintype.card A)) (invariant G) = signed G :=
  encoded G _

/-- Allocation is invariant under a relabelling and an exchange of endpoints. -/
theorem edge_separation {n : ℕ} {s t u v : Multiset (Shape n)}
    (g : Presents G s t) (h : Presents H u v) (pool : s+t=u+v)
    (p : ordinary G = ordinary H) :
    (s=u ∧ t=v ∨ s=v ∧ t=u) ∧ Nonempty (G ≃g H) := by
  rw [←unsigned_read,←unsigned_read] at p
  exact transport_recovery g h pool (no_loss p)

/-- Edge separation for the height-two branch presentation used at diameter seven. -/
theorem diameter_seven {s t u v : Multiset (Shape 2)}
    (g : Presents G s t) (h : Presents H u v) (pool : s+t=u+v)
    (p : signed G = signed H) :
    (s=u ∧ t=v ∨ s=v ∧ t=u) ∧ Nonempty (G ≃g H) := by
  rw [←signed_read,←signed_read] at p
  exact transport_recovery g h pool (no_sign_loss p)

end D7.Power
