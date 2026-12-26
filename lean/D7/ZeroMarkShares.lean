import D7.ZeroMarkExpansion

/-!
# Conditional shares of zero children

The two conditional factors are 1+aY^p and 1−Y^p. Their marked
coefficients divided by these factors are φ and ψ respectively.
The gap H will separate the centre contribution from individual rows.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk DualNumber

variable {K : Type} [Field K] (y z a : K)

def offFactor (p : ℕ) := 1+a*y^p
def onFactor (p : ℕ) := 1-y^p
def phi (p : ℕ) := a*y^p / offFactor y a p
def psi (p : ℕ) := -y^p / onFactor y p
def gap (p : ℕ) := phi y a p - psi y p

def RegularShares := ∀ p : ℕ, 0 < p → offFactor y a p ≠ 0 ∧ onFactor y p ≠ 0

def rowWeight (f : ℕ → K) (s : Trunk.Side) :=
  ((zeroRows s).map fun c => f c.card * labelSum z c).sum

def offWeight (m : Weights) := (m.map (offFactor y a)).prod
def onWeight (d : ℕ) (m : Weights) := y^d * (m.map (onFactor y)).prod

def plain (s : Trunk.Side) := offWeight y a (widths s)
def chosen (s : Trunk.Side) := onWeight y (degree s) (widths s)

def residualSum (s : Trunk.Side) := centreSum y z s - rowWeight z (gap y a) s

lemma gap_formula (p : ℕ) (hf : offFactor y a p ≠ 0) (hq : onFactor y p ≠ 0) :
    gap y a p = (1+a)*y^p / ((1-y^p)*(1+a*y^p)) := by
  change phi y a p - psi y p = (1+a)*y^p / (onFactor y p * offFactor y a p)
  rw [phi,psi]
  field_simp
  unfold offFactor onFactor
  ring

lemma row_weight_sub (f g : ℕ → K) (s : Trunk.Side) :
    rowWeight z (fun p => f p - g p) s = rowWeight z f s - rowWeight z g s := by
  unfold rowWeight
  simp only [sub_mul,Multiset.sum_map_sub]

lemma split_sum (s : Trunk.Side) :
    centreSum y z s + rowWeight z (psi y) s =
      rowWeight z (phi y a) s + residualSum y z a s := by
  rw [residualSum, show gap y a = fun p => phi y a p - psi y p from rfl,row_weight_sub]
  ring

lemma zero_row_positive {s : Trunk.Side} {c : Row} (h : c ∈ zeroRows s) : 0 < c.card := by
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp h
  exact Multiset.card_pos.mpr (Multiset.mem_filter.mp (Multiset.mem_filter.mp hb).1).2

lemma off_share {p : ℕ} (hf : offFactor y a p ≠ 0) (c : K) :
    childJet y a 0 p (increment c) 0 =
      pin (offFactor y a p) * increment (phi y a p*c) := by
  have e : offFactor y a p * phi y a p = a*y^p := by
    rw [phi,mul_div_cancel₀ _ hf]
  apply TrivSqZeroExt.ext
  · simp [childJet, State.transfer,selected,offFactor]
  simp [childJet,State.transfer,selected,← mul_assoc,e]

lemma on_share {p : ℕ} (hq : onFactor y p ≠ 0) (c : K) :
    childJet y a 0 p (increment c) 2 =
      pin y * pin (onFactor y p) * increment (psi y p*c) := by
  have e : onFactor y p * psi y p = -y^p := by
    rw [psi,mul_div_cancel₀ _ hq]
  apply TrivSqZeroExt.ext
  · simp [childJet,State.transfer,selected,onFactor]
    ring
  simp [childJet,State.transfer,selected,mul_assoc]
  linear_combination -y*c*e

lemma share_product (m : Multiset Row) (f g : Row → K) :
    (m.map fun c => pin (f c) * increment (g c)).prod =
      pin (m.map f).prod * increment (m.map g).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons c m ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih,Multiset.map_cons,Multiset.prod_cons,
        map_mul,Multiset.map_cons,Multiset.sum_cons,increment_add]
    ring

lemma off_side (h : RegularShares y a) (s : Trunk.Side) :
    sideJet y z a 0 1 s 0 = pin (plain y a s) * increment (rowWeight z (phi y a) s) := by
  have e : (zeroRows s).map (fun c => childJet y a 0 c.card (increment (1*labelSum z c)) 0) =
      (zeroRows s).map fun c => pin (offFactor y a c.card) * increment (phi y a c.card * labelSum z c) := by
    apply Multiset.map_congr rfl
    intro c hc
    rw [one_mul,off_share y a (h _ (zero_row_positive hc)).1]
  rw [sideJet,e,share_product]
  simp [plain,offWeight,widths,rowWeight]

lemma on_side (h : RegularShares y a) (s : Trunk.Side) :
    sideJet y z a 0 1 s 2 = pin (chosen y s) *
      increment (rowWeight z (phi y a) s + residualSum y z a s) := by
  have e : (zeroRows s).map (fun c => childJet y a 0 c.card (increment (1*labelSum z c)) 2) =
      (zeroRows s).map fun c =>
        pin (y * onFactor y c.card) * increment (psi y c.card * labelSum z c) := by
    apply Multiset.map_congr rfl
    intro c hc
    rw [one_mul,on_share y a (h _ (zero_row_positive hc)).2,map_mul]
  rw [sideJet,e,share_product,← split_sum y z a s,increment_add]
  have k : ((zeroRows s).map fun c => y * onFactor y c.card).prod =
      y^(widths s).card * ((widths s).map (onFactor y)).prod := by
    simp [Multiset.prod_map_mul,widths,Multiset.map_const']
  rw [k,chosen,onWeight,active_count,pow_add]
  simp [rowWeight]
  ring

end D7.Zero
