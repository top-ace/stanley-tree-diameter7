import D7.RowRecPoint

/-!
# Transverse variation of a positive neighbour

Keep x fixed and vary v by ε(z-1), g by εy. At a positive root
the terminal variation is a single increment. Its coefficient is
the ordinary share at either ordinary centre state and the shifted
share at the third state.
-/

noncomputable section
open DualNumber
namespace D7.RowRec
open D7.Zero (RatY varY constY pin increment increment_add edgeWeight)
open Trunk (Kind Limb tag childType row label)

variable {K : Type} [Field K] (x y z : K)

structure TransRegular : Prop where
  ordinary : ∀ k : Kind, 1+x*edgeWeight y z k≠0
  shifted : ∀ k : Kind, y+x*edgeWeight y z k≠0
  tips : ∀ i : ℕ, 1+x*z^i≠0

lemma trans_regular {y : K} (hy : y≠0) :
    TransRegular (varY K) (constY y) (constY z) := by
  have w (k : Kind) := ((at_literal 0 y).pow k.1).mul ((at_literal 0 z).pow k.2)
  exact ⟨fun k => ((at_one 0).add ((at_var 0).mul (w k))).nonzero (by simp),
    fun k => ((at_literal 0 y).add ((at_var 0).mul (w k))).nonzero (by simp [hy]),
    fun i => ((at_one 0).add ((at_var 0).mul ((at_literal 0 z).pow i))).nonzero (by simp)⟩

def varyingV := pin x + eps * pin (z-1)
def varyingG (a : K) := pin ((1+x)*a) + eps * pin y

def tipSlope (i : ℕ) := (z-1)*z^i/(1+x*z^i)

def parentBase (i : Fin 3) : K := if i=2 then y else 1

def rootSlope (i : Fin 3) (k : Kind) :=
  (x*edgeWeight y z k)/(parentBase y i+x*edgeWeight y z k)

def parentTerm (i : Fin 3) (k : Kind) : DualNumber K :=
  ![1+pin x*pin (edgeWeight y z k),
    pin y*(1+varyingV x z*pin (edgeWeight y z k)),
    pin y+pin x*pin (edgeWeight y z k)] i

lemma tip_increment {i : ℕ} (hn : 1+x*z^i≠0) :
    1+varyingV x z*pin z^i=pin (1+x*z^i) * increment (tipSlope x z i) := by
  rw [←map_pow]
  apply TrivSqZeroExt.ext
  · simp [varyingV]
  simp [varyingV,tipSlope,mul_div_cancel₀ _ hn]

lemma terminal_increment (reg : TransRegular x y z) (c : Row) :
    State.terminalProd (varyingV x z) (pin z) c =
      State.terminalProd (pin x) (pin z) c * increment (form (tipSlope x z) c) := by
  induction c using Multiset.induction_on with
  | empty => simp [State.terminalProd,form]
  | cons i c ih =>
    rw [State.terminalProd,State.terminalProd,Multiset.map_cons,Multiset.map_cons,
      Multiset.prod_cons,Multiset.prod_cons,←State.terminalProd,←State.terminalProd,
      tip_increment x z (reg.tips i),ih,form,form,Multiset.map_cons,Multiset.sum_cons,
      increment_add,
      map_add,map_mul,map_pow,map_one]
    ring

lemma jet_factor (a b : DualNumber K) (d : K) (hn : a.fst+b.fst≠0) :
    a+b*increment d=(a+b)*increment (b.fst/(a.fst+b.fst)*d) := by
  apply TrivSqZeroExt.ext
  · simp
  simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add,DualNumber.snd_mul,
    D7.Zero.increment_fst,D7.Zero.increment_snd]
  field_simp
  ring

lemma parent_increment (a : K) (reg : TransRegular x y z) (k : Kind) (d : K) (i : Fin 3) :
    State.transfer (pin x) (varyingV x z) (pin y) (varyingG x y a)
      ![1,pin (edgeWeight y z k)*increment d,0] i =
      parentTerm x y z i k*increment (rootSlope x y z i k*d) := by
  let w := edgeWeight y z k
  have s₀ := jet_factor 1 (pin x * pin w) d (by simpa using reg.ordinary k)
  have s₁ := jet_factor 1 (varyingV x z * pin w) d (by simpa [varyingV] using reg.ordinary k)
  have s₂ := jet_factor (pin y) (pin x * pin w) d (by simpa using reg.shifted k)
  rcases State.states i with rfl|rfl|rfl
  · simpa [State.transfer,parentTerm,rootSlope,parentBase,w,mul_assoc] using s₀
  · simp [varyingV] at s₁
    simp [State.transfer,parentTerm,rootSlope,parentBase,varyingV]
    unfold w at s₁
    linear_combination pin y * s₁
  simpa [State.transfer,parentTerm,rootSlope,parentBase,w,mul_assoc] using s₂

lemma bright_increment (a : K) (reg : TransRegular x y z) {b : Limb} (hl : label b≠0)
    (i : Fin 3) :
    State.message (pin x) (varyingV x z) (pin y) (pin z) (varyingG x y a) 2 b i =
      State.terminalProd (pin x) (pin z) (row b) * parentTerm x y z i (childType (tag b)) *
        increment (rootSlope x y z i (childType (tag b)) * form (tipSlope x z) (row b)) := by
  have hb : b≠0 := by rintro rfl; exact hl (by simp [label])
  let g := varyingG x y a
  let D := State.terminalProd (pin x) (pin z) (row b)
  have e : State.lowThree (pin x) (varyingV x z) (pin y) (pin z) g b =
      fun j => D * ![1,pin (edgeWeight y z (childType (tag b))) *
        increment (form (tipSlope x z) (row b)),0] j := by
    obtain ⟨h₀,h₁,h₂⟩ := State.three_below (pin x) (varyingV x z) (pin y) (pin z) g b
    funext j
    rcases State.states j with rfl|rfl|rfl
    · simpa [D] using h₀
    · rw [h₁,terminal_increment x y z reg]
      simp [edgeWeight,childType,tag,D]
      ring
    · rw [h₂,zero_pow hl]; simp
  rw [State.three_limb _ _ _ _ _ hb,e,State.transfer_scale,parent_increment x y z a reg,
    ←mul_assoc]

end D7.RowRec
