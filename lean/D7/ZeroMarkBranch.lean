import D7.ZeroMarkJet

/-!
# Ordinary and selected contributions of a single branch

After its ordinary type factors are removed, a positive branch marks
only the third state of its parent. A zero child is still summed over
three states, and its third entry is marked by its own terminal row.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk DualNumber

variable {K : Type} [Field K] (y z a : K)

def labelSum (c : Row) := (c.map fun j => z^j).sum

def neighbour (b : Limb) := y^(row b).card * z^label b

def posMark (b : Limb) := if label b=0 then 0 else neighbour y z b

def baseSum (b : Limb) := labelSum z (row b) + posMark y z b

def delta := y⁻¹-1

def selected (p : ℕ) (d : DualNumber K) : DualNumber K := pin (y^p) * d

def childJet (x : DualNumber K) (p : ℕ) (d : DualNumber K) :=
  State.transfer x x (pin y) ((1+x)*pin a) ![1,pin (y^p),selected y p d]

def litJet (d : DualNumber K) : Fin 3 → DualNumber K := ![1,pin y,pin y*d]

def actualLimb (b : Limb) :=
  State.message eps eps (pin y) (pin z) ((1+eps)*pin a) 2 b

lemma terminal_jet (c : Row) :
    State.terminalProd eps (pin z) c = increment (labelSum z c) := by
  induction c using Multiset.induction_on with
  | empty => simp [State.terminalProd,labelSum]
  | cons i c ih =>
    rw [State.terminalProd,Multiset.map_cons,Multiset.prod_cons,← State.terminalProd,
      ih,← map_pow,increment_eps]
    simp [labelSum,increment_add]

lemma select_one (hy : y ≠ 0) (d : K) :
    pin y + eps * pin d = increment d * (pin y * increment (delta y*d)) := by
  apply TrivSqZeroExt.ext
  · simp
  simp only [TrivSqZeroExt.snd_add,DualNumber.snd_mul,pin_fst,pin_snd,increment_snd,
    increment_fst,TrivSqZeroExt.fst_mul,DualNumber.fst_eps,DualNumber.snd_eps,delta]
  field_simp
  ring

lemma selected_terminals (hy : y ≠ 0) (c : Row) :
    State.starProd eps (pin y) (pin z) c =
      increment (labelSum z c) * selected y c.card (increment (delta y*labelSum z c)) := by
  induction c using Multiset.induction_on with
  | empty => simp [State.starProd,labelSum,selected]
  | cons i c ih =>
    rw [State.starProd,Multiset.map_cons,Multiset.prod_cons,← State.starProd,ih,
      ← map_pow,select_one y hy]
    simp only [selected,labelSum,Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,
      mul_add,increment_add,pow_succ,map_mul]
    ring

lemma trim_limb (hy : y ≠ 0) {b : Limb} (hb : b ≠ 0) (i : Fin 3) :
    actualLimb y z a b i =
      increment (labelSum z (row b)) *
      State.transfer eps eps (pin y) ((1+eps)*pin a)
        ![1, pin (neighbour y z b), if label b = 0 then
          selected y (row b).card (increment (delta y * labelSum z (row b))) else 0] i := by
  let L := State.lowThree eps eps (pin y) (pin z) ((1+eps)*pin a) b
  let M : Fin 3 → DualNumber K := ![1,pin (neighbour y z b),if label b=0 then
    selected y (row b).card (increment (delta y * labelSum z (row b))) else 0]
  have e : L = fun j => increment (labelSum z (row b)) * M j := by
    obtain ⟨u,v,w⟩ := State.three_below eps eps (pin y) (pin z) ((1+eps)*pin a) b
    funext j
    rcases State.states j with rfl|rfl|rfl
    · simp [L,M,u,terminal_jet]
    · simp [L,M,v,neighbour,terminal_jet,mul_comm]
    · by_cases hl : label b = 0
      · simp [L,M,w,hl,selected_terminals y z hy]
      simp [L,M,w,hl,zero_pow hl]
  unfold L at e
  rw [actualLimb,State.three_limb _ _ _ _ _ hb, e,State.transfer_scale]

lemma lit_transfer (hy : y ≠ 0) (d : K) (i : Fin 3) :
    State.transfer eps eps (pin y) ((1+eps)*pin a) ![1,pin d,0] i =
      increment d * litJet y (increment (delta y*d)) i := by
  rcases State.states i with rfl|rfl|rfl
  · simp [State.transfer,litJet,increment_eps]
  · simp [State.transfer,litJet]
    rw [← increment_eps]
    ring
  · simpa [State.transfer,litJet] using select_one y hy d

lemma dark_limb_jet (hy : y ≠ 0) {b : Limb} (hb : b ≠ 0) (hl : label b = 0) (i : Fin 3) :
    actualLimb y z a b i = increment (baseSum y z b) *
      childJet y a eps (row b).card (increment (delta y * labelSum z (row b))) i := by
  rw [trim_limb y z a hy hb]
  simp [baseSum,posMark,hl,neighbour,childJet]

lemma lit_limb_jet (hy : y ≠ 0) {b : Limb} (hl : label b ≠ 0) (i : Fin 3) :
    actualLimb y z a b i = increment (baseSum y z b) *
      litJet y (increment (delta y*posMark y z b)) i := by
  have hb : b ≠ 0 := by rintro rfl; exact hl (by simp [label])
  rw [trim_limb y z a hy hb,ite_eq_right hl,lit_transfer y a hy]
  simp [baseSum,posMark,hl,increment_add,mul_assoc]

end D7.Zero
