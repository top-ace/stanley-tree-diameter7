import D7.StateMixRead

/-!
# The actual two-centre equation on the transverse curve

Here the independent variables of ℚ[Y][T] are Y and T. Take
x = 2, z = 3 and v = 2(1+T)^L. The three-state relation fixes g.
The unsuppressed weights of the two parent states are explicit.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def constBi : ℚ →+* Bi := C.comp C
def gridX : Bi := constBi 2
def gridZ : Bi := constBi 3
def gridY : Bi := C X
def gridV (L : ℕ) := liftT (stretchV L)
def gridG (L : ℕ) :=
  (gridY*(1+gridV L)-gridZ*(1+gridX))*constBi (1/2)

lemma gridX_eq : gridX = 2 := by rw [gridX,map_ofNat]
lemma gridZ_eq : gridZ = 3 := by rw [gridZ,map_ofNat]

lemma grid_relation (L : ℕ) :
    gridY*(1+gridV L)+gridG L = gridZ*(1+gridX+gridG L) := by
  have e : (2:Bi)*constBi (1/2)=1 := by
    simpa only [_root_.map_ofNat,_root_.map_mul,_root_.map_one] using
      congrArg constBi (show (2:ℚ)*(1/2)=1 by norm_num)
  rw [gridG,gridZ_eq]
  linear_combination -(gridY*(1+gridV L)-3*(1+gridX))*e

def branchUnit (l : Multiset Tag) : ℚ := (l.map fun j => terminalUnit j.2).prod
def gridWeight (L : ℕ) (b : Bool) := if b then gridV L else gridX

lemma grid_rewrite (L : ℕ) (b : Bool) :
    gridWeight L b = gridX * liftT (amplitude L b) := by
  cases b
  · simp [gridWeight,amplitude]
  simp only [gridWeight,amplitude,ite_true,gridV,stretchV,_root_.map_mul,lift_C]
  rfl

lemma grid_terminal_x (c : Row) :
    terminalProd gridX gridZ c = constBi (terminalUnit c) := by
  simp only [terminalUnit,terminalProd,map_multiset_prod,Multiset.map_map,Function.comp_def,
    _root_.map_add,_root_.map_one,_root_.map_mul,_root_.map_pow]
  rfl

lemma grid_terminal_v (L : ℕ) (c : Row) :
    terminalProd (gridV L) gridZ c = liftT (terminalProd (stretchV L) sampleZ c) := by
  simp only [terminalProd,map_multiset_prod,Multiset.map_map,Function.comp_def,
    _root_.map_add,_root_.map_one,_root_.map_mul,_root_.map_pow,sampleZ,lift_C,gridV]
  rfl

lemma grid_child (L : ℕ) (b : Bool) (j : Tag) :
    litTerm gridX (gridV L) gridY gridZ (gridWeight L b) j =
      constBi (terminalUnit j.2) * response L b j := by
  have h : constBi (terminalUnit j.2) * constBi (terminalUnit j.2)⁻¹ = 1 := by
    rw [←_root_.map_mul,mul_inv_cancel₀ (unit_positive _).ne',_root_.map_one]
  have hs : liftT (C (seed j.1)) = gridX * gridZ^j.1 := by
    rw [lift_C]
    change constBi (2*3^j.1) = _
    rw [_root_.map_mul,_root_.map_pow]
    rfl
  have hi : liftT (C (terminalUnit j.2)⁻¹) = constBi (terminalUnit j.2)⁻¹ := lift_C _
  have he : C (X^j.2.card) = gridY^j.2.card := _root_.map_pow C X _
  rw [litTerm,grid_terminal_x,grid_terminal_v,grid_rewrite,response,mark,terminalRatio,
    _root_.map_mul liftT,_root_.map_mul liftT,_root_.map_mul liftT,hs,hi,he]
  linear_combination -(gridX * liftT (amplitude L b) * gridY^j.2.card * gridZ^j.1 *
    liftT (terminalProd (stretchV L) sampleZ j.2))*h

lemma grid_child_product (L : ℕ) (b : Bool) (l : Multiset Tag) :
    (l.map (litTerm gridX (gridV L) gridY gridZ (gridWeight L b))).prod =
      constBi (branchUnit l) * responseProd L b l := by
  rw [funext (grid_child L b),Multiset.prod_map_mul,branchUnit,
    map_multiset_prod,Multiset.map_map,responseProd]
  rfl

def gridLeft (L : ℕ) (s : Side) :=
  terminalProd gridX gridZ (direct s) *
    ((zeroRows s).map (darkTerm gridX (gridV L) gridY gridZ (gridG L) 1 gridX)).prod

def gridRight (L : ℕ) (s : Side) :=
  gridY^effective s * gridZ^Trunk.leaves s * terminalProd (gridV L) gridZ (direct s) *
    ((zeroRows s).map (darkTerm gridX (gridV L) gridY gridZ (gridG L) gridY (gridV L))).prod

lemma grid_open (L : ℕ) (s : Side) :
    leftState gridX (gridV L) gridY gridZ (gridG L) s =
      constBi (branchUnit (positive s)) * gridLeft L s * responseProd L false (positive s) ∧
    rightState gridX (gridV L) gridY gridZ (gridG L) s =
      constBi (branchUnit (positive s)) * gridRight L s * responseProd L true (positive s) := by
  have h₀ := grid_child_product L false (positive s)
  have h₁ := grid_child_product L true (positive s)
  simp only [gridWeight,Bool.false_eq_true,ite_false,ite_true] at h₀ h₁
  rw [leftState,rightState,ordinaryTerm,ordinaryTerm,h₀,h₁,gridLeft,gridRight]
  constructor <;> ring

end D7.State

