import D7.RowRecCommon
import D7.Marked

/-!
# Evaluation at reciprocal series on a finite interval

Laurent exponents are stored as unrestricted sequences. A multiplicative
map on the whole algebra is obtained by retaining a finite interval.
Only finitely many coordinates matter for any instance of the comparison.
-/
noncomputable section
open OrderDual Filter
namespace D7.Arc
open SeriesOps Pole

def seriesUnit (i : ℕ) : PSˣ := Units.mkOfMulEqOne (Y i) (1+SeriesOps.y i)
  (by rw [mul_comm]; exact MvPowerSeries.mul_inv_cancel _ (by simp [SeriesOps.y]))

def weights (N : ℕ) : Multiplicative Pole.Vector →* PSˣ where
  toFun v := ∏ i ∈ Finset.range (N+1), seriesUnit i ^ v.toAdd i
  map_one' := by simp
  map_mul' a b := by
    simp only [show (a*b).toAdd=a.toAdd+b.toAdd from rfl,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]

def evaluate (N : ℕ) : Laurent →ₐ[ℚ] PS :=
  AddMonoidAlgebra.lift ℚ PS Pole.Vector ((Units.coeHom PS).comp (weights N))

variable {N i : ℕ}

lemma weight_y (h : i≤N) : weights N (Multiplicative.ofAdd (basis i))=seriesUnit i := by
  change (∏ k ∈ Finset.range (N+1), seriesUnit k ^ basis i k)=_
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · simp [basis]
  intro k _ ne
  simp [basis,ne]

lemma eval_y (h : i≤N) : evaluate N (Pole.y i)=Y i := by
  rw [evaluate,Pole.y,unit,AddMonoidAlgebra.lift_single,one_smul,MonoidHom.comp_apply,weight_y h]
  rfl

lemma eval_b (h : i≤N) : evaluate N (b i)=1+SeriesOps.y i := by
  rw [evaluate,b,unit,AddMonoidAlgebra.lift_single,one_smul,MonoidHom.comp_apply,
    show Multiplicative.ofAdd (-basis i)=(Multiplicative.ofAdd (basis i))⁻¹ from rfl,map_inv,weight_y h]
  rfl

lemma eval_z (h : i+1≤N) : evaluate N (z i)=ratio (toDual i) := by
  rw [z_eq,map_mul,eval_y h,eval_b (by omega),mul_comm];rfl

def atZ : MP →ₐ[ℚ] Laurent := MvPolynomial.aeval (fun i => z (ofDual i))

lemma eval_poly (p : MP) : ∀ᶠ N in atTop, evaluate N (atZ p)=evalAt p ratio := by
  change ∀ᶠ N in atTop, evaluate N (atZ p)=MvPolynomial.eval₂Hom MvPowerSeries.C ratio p
  induction p using MvPolynomial.induction_on with
  | C r =>
    apply Eventually.of_forall
    intro N
    rw [atZ,MvPolynomial.aeval_C,AlgHom.commutes,MvPowerSeries.algebraMap_apply,
      MvPolynomial.eval₂Hom_C];rfl
  | add f g ih jh =>
    filter_upwards [ih,jh] with N a b
    rw [map_add,map_add,map_add,a,b]
  | mul_X f i ih =>
    filter_upwards [ih,eventually_ge_atTop (ofDual i+1)] with N a b
    rw [map_mul,map_mul,map_mul,a,MvPolynomial.eval₂Hom_X',atZ,MvPolynomial.aeval_X,eval_z b]
    rfl

end D7.Arc
