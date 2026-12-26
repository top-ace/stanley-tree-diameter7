import D7.PositiveModel

/-! # Matching the normalized and the graph-derived branch series -/
noncomputable section
open PowerSeries
namespace D7.Machine
open Trunk

variable {R : Type} [CommRing R] (M : Model R)

def edge : (Open R)⟦X⟧ := C (Hub.edgeVar M.u)
def norm (a : Tag) : R := Hub.rate M.b a.1 * Hub.base M.b a.2
def factor (a : Tag) :=
  scalar (C (norm M a))*turn (Hub.attached X (C M.u) (C ∘ M.y) a)

lemma turn_edge : turn (Hub.edgeVar (C M.u))=edge M := by
  rw [Hub.edgeVar,map_sub,turn_X,turn_C,scalar,map_C,edge,Hub.edgeVar,map_sub]

lemma norm_lower (i : ℕ) (hi : 0 < i) :
    scalar (C (M.b i))*turn (Hub.lower X (C M.u) (C ∘ M.y) i)=FD.linear (terminal M) i := by
  simp only [Hub.lower,Hub.shifted,Function.comp_apply,map_add,map_mul,turn_C,turn_edge,
    map_pow turn,turn_X,scalar,PowerSeries.map_C,PowerSeries.map_X,FD.linear,
    terminal,root,map_mul,edge,map_pow C]
  rw [mul_add,←map_mul,←map_mul,mul_comm (M.b i),M.inv i hi,map_one,map_one]
  ring

lemma norm_bundle (c : Row) (hc : ∀ i ∈ c, 0 < i) :
    scalar (C (Hub.base M.b c))*turn (Hub.bundle X (C M.u) (C ∘ M.y) c)=
    (c.map (FD.linear (terminal M))).prod := by
  induction c using Multiset.induction_on with
  | empty => simp [Hub.base,Hub.bundle]
  | cons i c ih =>
    rw [Hub.base_cons,Hub.bundle_cons,map_mul,map_mul,map_mul turn,mul_mul_mul_comm,
      norm_lower M i (hc i (Multiset.mem_cons_self ..)),ih (fun _ h => hc _ (Multiset.mem_cons_of_mem h)),
      Multiset.map_cons,Multiset.prod_cons]

lemma norm_sitting (a : Tag) (ha : 0 < a.1) (hc : ∀ i ∈ a.2, 0 < i) :
    scalar (C (norm M a))*turn (Hub.sitting X (C M.u) (C ∘ M.y) a)=openRow M a.1 a.2 := by
  rw [norm,Hub.rate,ite_eq_right ha.ne',Hub.sitting,map_mul,map_mul scalar,map_mul turn,
    mul_mul_mul_comm,norm_bundle M _ hc,map_pow turn,turn_X,openRow,FD.chain,index,
    max_eq_left ha,root,map_mul C,map_pow C]
  simp only [scalar,PowerSeries.map_C]

lemma zero_root (h : ℕ) (c : Row) : PowerSeries.map Polynomial.constantCoeff (openRow M h c)=0 := by
  have n : index h ≠ 0 := by unfold index;omega
  rw [openRow,FD.chain,map_mul,PowerSeries.map_C,root,map_mul,map_pow]
  simp [n]

lemma close_sitting (a : Tag) (ha : 0 < a.1) (hc : ∀ i ∈ a.2, 0 < i) :
    C (norm M a)*Hub.phi X (C M.u) (C ∘ M.y)
      (Hub.sitting X (C M.u) (C ∘ M.y) a)=cut M a.1 a.2 := by
  rw [specialize,←pull,norm_sitting M a ha hc,shut_eq,zero_root,mul_zero,add_zero]
  rfl

theorem positive_factor (a : Tag) (ha : 0 < a.1) (hc : ∀ i ∈ a.2, 0 < i) :
    factor M a=scalar (cut M a.1 a.2)*FD.join (attach M a.1) a.2 := by
  rw [factor,Hub.attached,ite_eq_right ha.ne',map_add turn,turn_C,map_mul turn,map_mul turn,
    turn_C,turn_edge,mul_add,←map_mul,close_sitting M a ha hc,FD.join,mul_add,mul_one,
    mul_left_comm _ X,attach_eq,meet]
  rw [scalar,PowerSeries.map_X]
  have e := norm_sitting M a ha hc
  unfold scalar at e
  rw [←e,edge]
  ring

lemma empty_factor : factor M (0,0)=C Polynomial.X := by
  simp [factor,norm,Hub.rate,Hub.base,Hub.attached,Hub.bundle,Hub.remainder,
    Hub.quotient,Hub.edgeVar,turn_X]

end D7.Machine
