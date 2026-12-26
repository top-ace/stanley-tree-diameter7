import D7.ZeroFreeBranch

/-!
# Leading terms of the two kinds of centre inputs

The list of ordinary rows includes direct terminals as empty rows. An
empty row has mean one and centred product zero, accounting exactly
for the indicator of a centre with no terminals.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

def brightRows (s : Trunk.Side) : Multiset Row := (Deck.bright s).map Prod.snd
def loadSize (s : Trunk.Side) := (s.map volume).sum

lemma load_mass (s : Trunk.Side) (h : leaves s = 0) :
    Hub.mass (fun i => (X:R)^i) s = X^loadSize s := by
  have e (b : Limb) : Hub.localMass (fun i => (X:R)^i) b = X^volume b := by
    have k (c : Row) : Hub.base (fun i => (X:R)^i) c = X^c.sum := by
      induction c using Multiset.induction_on with
      | empty => simp [Hub.base]
      | cons i c ih => rw [Hub.base_cons,ih,Multiset.sum_cons,pow_add]
    by_cases hl : label b = 0 <;> simp [Hub.localMass,Hub.rate,k,hl,volume,pow_add]
  rw [Hub.mass,Hub.unheaded,funext e, State.product_powers]
  simp [Hub.rate,h,loadSize]

lemma load_invariant {a b c d : Trunk.Side} (m : Trunk.Match a b c d) (e : Aligned a b c d) :
    loadSize a + loadSize b = loadSize c + loadSize d := by
  have k := Hub.mass_invariant (fun i => (X:R)^i) m
  rw [load_mass a e.left.1,load_mass b e.left.2,load_mass c e.right.1,load_mass d e.right.2,
    ←pow_add,←pow_add] at k
  exact power_inj k

lemma terminal_order (s : Trunk.Side) :
    belowCost s = (posStars s).card + terminalCount s + (widths s).sum := by
  have e := cost_by_order s
  rw [root_order] at e
  omega

lemma pressure_invariant {a b c d : Trunk.Side} (m : Trunk.Match a b c d) (e : Aligned a b c d) :
    terminalCount a + terminalCount b = terminalCount c + terminalCount d := by
  have k := positive_count_eq m
  have ha := e.headA
  have hb := e.headB
  rw [active_count,active_count,e.sizesA] at ha
  rw [active_count,active_count,e.sizesB] at hb
  simp only [positiveCount,sideCost,e.left.1,e.left.2,e.right.1,e.right.2,
    ite_true,terminal_order,e.sizesA,e.sizesB] at k
  omega

variable {K : Type} [CommRing K] (s : K) (μ : ℕ → K)

def meanProduct (a : Trunk.Side) := ((brightRows a).map (rowMean s μ)).prod
def defectProduct (a : Trunk.Side) := ((brightRows a).map (rowDefect s μ)).prod

def fixedValue (a : Trunk.Side) :=
  (-1:K)^(widths a).card * s^loadSize a * meanProduct s μ a

def freeValue (a : Trunk.Side) :=
  C (s^(widths a).card * s^loadSize a) * defectProduct s μ a

lemma rows_cons (b : Limb) (a : Trunk.Side) :
    brightRows (b ::ₘ a) = if label b = 0 then brightRows a else row b ::ₘ brightRows a := by
  by_cases h : label b = 0 <;> simp [brightRows,Deck.bright,h,tag]

lemma terminal_cons (b : Limb) (a : Trunk.Side) :
    terminalCount (b ::ₘ a) = if label b=0 then terminalCount a else (row b).card + terminalCount a := by
  rw [terminalCount,posStars_cons]
  split <;> simp [terminalCount,Trunk.star]

lemma side_cons (b : Limb) (a : Trunk.Side) :
    Hub.side (freeFunctional s μ) (b ::ₘ a) = freeBranch s μ b * Hub.side (freeFunctional s μ) a := by
  simp [Hub.side,freeBranch]

lemma side_limits (hm : unitMoments μ) {a : Trunk.Side} (ha : leaves a = 0) :
    ScalarLead (special K (Hub.side (freeFunctional s μ) a)) (terminalCount a) (fixedValue s μ a) ∧
    SeriesLead (substitute s (Hub.side (freeFunctional s μ) a)) (terminalCount a) (freeValue s μ a) := by
  induction a using Multiset.induction_on with
  | empty =>
    constructor <;> refine ⟨1,?_,?_⟩ <;>
      simp [Hub.side,terminalCount,posStars,fixedValue,freeValue,loadSize,meanProduct,
        defectProduct,brightRows,Deck.bright,widths,zeroRows,children]
  | cons b a ih =>
    have hb : b ≠ 0 := by rintro rfl; simp [leaves] at ha
    have ha' : leaves a = 0 := by simpa [leaves,hb,Ne.symm hb] using ha
    obtain ⟨h₀,h₁⟩ := ih ha'
    rw [side_cons,map_mul,map_mul,terminal_cons]
    by_cases hl : label b=0
    · rw [ite_eq_left hl]
      have e : fixedValue s μ (b ::ₘ a) = -(s^volume b) * fixedValue s μ a := by
        simp [fixedValue,meanProduct,widths_cons,hb,hl,rows_cons,loadSize,pow_add,pow_succ]
        ring
      have f : freeValue s μ (b ::ₘ a) = C (s^volume b*s) * freeValue s μ a := by
        simp [freeValue,defectProduct,widths_cons,hb,hl,rows_cons,loadSize,pow_add,pow_succ]
        ring
      rw [e,f]
      simpa only [zero_add] using And.intro ((dark_special s μ hm hb hl).mul h₀)
        ((dark_ordinary s μ hm hb hl).mul h₁)
    rw [ite_eq_right hl]
    have e : fixedValue s μ (b ::ₘ a) = s^volume b * rowMean s μ (row b) * fixedValue s μ a := by
      simp [fixedValue,meanProduct,widths_cons,hl,rows_cons,loadSize,pow_add]
      ring
    have f : freeValue s μ (b ::ₘ a) =
        C (s^volume b) * rowDefect s μ (row b) * freeValue s μ a := by
      simp [freeValue,defectProduct,widths_cons,hl,rows_cons,loadSize,pow_add]
      ring
    rw [e,f]
    exact ⟨(positive_special s μ hm hl).mul h₀,(positive_ordinary s μ hm hl).mul h₁⟩

end D7.Zero
