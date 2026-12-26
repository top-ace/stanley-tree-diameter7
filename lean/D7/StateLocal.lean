import D7.StateJet

/-!
# Local contributions to the first variation

A zero vertex of weight d changes the contribution of a selected
positive neighbour by ratio(d)/y. Its own variation is bias(d).
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable (y z g : ℚ)

def labelsAt (z : ℚ) (c : Row) := (c.map fun i => z^i).sum
def normal (y g : ℚ) (d : ℕ) := 1+g*y^d
def ratio (y g : ℚ) (d : ℕ) := (y+g*y^d)/normal y g d
def bias (y g : ℚ) (d : ℕ) := (1+g)*y^d/normal y g d

def litScore (y z : ℚ) (a : Tag) := labelsAt z a.2 + y^a.2.card*z^a.1
def darkScore (c : Row) := bias y g c.card + ratio y g c.card * labelsAt z c / y

lemma normal_pos {y g : ℚ} (hy : 0 < y) (hg : 0 < g) (d : ℕ) : 0 < normal y g d := by
  unfold normal
  positivity

lemma terminal_jet (c : Row) : terminalProd tick (fixed z) c = flow 1 (labelsAt z c) := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd,labelsAt,flow_one]
  | cons i c ih =>
    have h : 1 + tick * fixed z ^ i = flow 1 (z^i) := by
      rw [←flow_one,tick_increment one_ne_zero,fixed_pow,fixed_fst,zero_add,div_one]
    rw [terminalProd,Multiset.map_cons,Multiset.prod_cons,←terminalProd,h,ih,flow_mul,one_mul]
    simp [labelsAt]

lemma star_jet (hy : 0 < y) (c : Row) :
    starProd tick (fixed y) (fixed z) c = flow (y^c.card) (labelsAt z c / y) := by
  induction c using Multiset.induction_on with
  | empty => simp [starProd,labelsAt,flow_one]
  | cons i c ih =>
    have h : fixed y + tick * fixed z ^ i = flow y (z^i/y) := by
      rw [fixed,tick_increment hy.ne',fixed_pow,fixed_fst,zero_add]
    rw [starProd,Multiset.map_cons,Multiset.prod_cons,←starProd,h,ih,
      flow_mul,Multiset.card_cons,pow_succ']
    simp [labelsAt,add_div]

lemma lit_jet (a : Tag) :
    litTerm tick tick (fixed y) (fixed z) tick a = flow 1 (litScore y z a) := by
  rw [litTerm,terminal_jet,fixed_pow,fixed_pow,
    mul_assoc tick, mul_assoc tick, tick_increment one_ne_zero]
  simp [TrivSqZeroExt.fst_mul,flow_fst,fixed_fst,litScore]

lemma dark_jet (hy : 0 < y) (hg : 0 < g) (c : Row) :
    darkTerm tick tick (fixed y) (fixed z) (flow g 1) 1 tick c =
      flow (normal y g c.card) (darkScore y z g c) := by
  rw [darkTerm,one_mul,terminal_jet,fixed_pow,mul_assoc tick,
    tick_increment one_ne_zero,star_jet y z hy,flow_mul,
    flow_mix (normal_pos hy hg c.card).ne']
  simp only [TrivSqZeroExt.fst_mul,flow_fst,fixed_fst,mul_one,div_one]
  unfold darkScore ratio bias normal
  congr 1
  have h : 1+g*y^c.card ≠ 0 := (normal_pos hy hg _).ne'
  field_simp
  ring

lemma dark_selected (hy : 0 < y) (hg : 0 < g) (c : Row) :
    (darkTerm tick tick (fixed y) (fixed z) (flow g 1) (fixed y) tick c).fst =
      normal y g c.card * ratio y g c.card := by
  rw [darkTerm,terminal_jet,star_jet y z hy,fixed_pow]
  simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,fixed_fst,tick_fst,flow_fst,
    zero_mul,add_zero,mul_one,ratio,mul_div_cancel₀ _ (normal_pos hy hg _).ne']

end D7.State

