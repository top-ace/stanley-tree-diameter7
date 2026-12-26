import D7.BranchLink
import D7.StateRecognize

/-! # Exact two-centre formula with the positive factors separated -/
noncomputable section
open PowerSeries
namespace D7.Machine
open Trunk Deck

variable {R : Type} [CommRing R] (M : Model R)

def site (l : ℕ) (A : Multiset Row) :=
  scalar (C (Hub.rate M.b l))*C Polynomial.X^l*
    (A.map fun c => factor M (0,c)).prod

def core (s : Side) := site M (leaves s) (zeroRows s)
def half (s : Side) := core M s * bound M (bright s)
def both (p q : (Open R)⟦X⟧) :=
  shut M.u M.y p*shut M.u M.y q+X*shut M.u M.y (edge M*p*q)
def value (s t : Side) := free M (bright s + bright t)*both M (half M s) (half M t)

lemma all_factors (s : Side) :
    scalar (C (Hub.unheaded M.b s))*turn (Hub.arm X (C M.u) (C ∘ M.y) s)=
      ((s.map tag).map (factor M)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [Hub.unheaded,Hub.arm]
  | cons b s ih =>
    simp only [Hub.unheaded,Hub.arm,Multiset.map_cons,Multiset.prod_cons,map_mul] at ih ⊢
    rw [mul_mul_mul_comm,ih]
    rfl

lemma positive_part (A : Bag) (hp : ∀ a ∈ A, 0 < a.1 ∧ ∀ i ∈ a.2, 0 < i) :
    (A.map (factor M)).prod=scalar (free M A)*bound M A := by
  induction A using Multiset.induction_on with
  | empty => simp [free,bound,FD.openPool,FD.pool]
  | cons a A ih =>
    have h := hp a (Multiset.mem_cons_self ..)
    rw [Multiset.map_cons,Multiset.prod_cons,positive_factor M a h.1 h.2,
      ih (fun _ k => hp _ (Multiset.mem_cons_of_mem k))]
    unfold free bound FD.openPool
    rw [FD.pool_cons,FD.pool_cons,map_mul,mul_mul_mul_comm]

lemma bright_valid (s : Side) : ∀ a ∈ bright s, 0 < a.1 ∧ ∀ i ∈ a.2, 0 < i := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
  exact ⟨Nat.pos_of_ne_zero (Multiset.mem_filter.mp hb).2,row_pos b⟩

lemma decomposed (s : Side) :
    ((s.map tag).map (factor M)).prod =
      C Polynomial.X^(leaves s) * ((zeroRows s).map fun c => factor M (0,c)).prod *
        ((bright s).map (factor M)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [leaves,zeroRows,children,bright]
  | cons b s ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,ih]
    by_cases a : b=0
    · subst b
      simp [tag_nil,empty_factor,leaves,Multiset.count_cons_self,zeroRows,children,
        bright,nil_row,label,pow_succ]
      ring
    have q : leaves (b ::ₘ s)=leaves s := by simp [leaves,Ne.symm a]
    rw [q]
    by_cases h : label b=0
    · have ne : row b≠0 := by
        intro e
        exact a (tag_injective ((show tag b=(0,0) from Prod.ext h e).trans tag_nil.symm))
      simp [bright,zeroRows,children,h,ne]
      rw [show tag b=(0,row b) from Prod.ext h rfl]
      ring
    by_cases hr : row b=0 <;> simp [bright,zeroRows,children,h,hr] <;> ring

lemma half_eq (s : Side) :
    scalar (C (Hub.mass M.b s))*turn (Hub.arm X (C M.u) (C ∘ M.y) s)=
      scalar (free M (bright s))*half M s := by
  rw [Hub.mass,map_mul,map_mul, mul_assoc,all_factors,decomposed,
    positive_part M _ (bright_valid s),half,core,site]
  ring

lemma scale_both (p q : (Open R)⟦X⟧) (a b : R⟦X⟧) :
    both M (scalar a*p) (scalar b*q)=a*b*both M p q := by
  rw [both,both,pull,pull,show edge M*(scalar a*p)*(scalar b*q)=
    scalar a*(scalar b*(edge M*p*q)) by ring,pull,pull]
  ring

lemma raw (p q : Polynomial (R⟦X⟧)) :
    Hub.combine X (C M.u) (C ∘ M.y) p q=both M (turn p) (turn q) := by
  rw [Hub.combine,specialize,specialize,specialize,map_mul turn,map_mul turn,turn_edge,both]

lemma machine (s t : Side) :
    C (Hub.mass M.b s*Hub.mass M.b t)*
      Hub.combine X (C M.u) (C ∘ M.y) (Hub.arm X (C M.u) (C ∘ M.y) s)
        (Hub.arm X (C M.u) (C ∘ M.y) t)=value M s t := by
  rw [raw,map_mul C,←scale_both,half_eq,half_eq,scale_both,value]
  simp only [free,FD.pool_add]

theorem identical [IsDomain R] {s t u v : Side} (m : Match s t u v) :
    value M s t=value M u v := by
  have hc : Hub.bareCount s t=Hub.bareCount u v := by
    rcases State.centre_status m with ⟨a,b⟩|⟨a,b⟩ <;>
      unfold State.sameStatus at a b <;> simp only [Hub.bareCount,Hub.nullity,a,b,add_comm]
  rw [←machine,←machine,Hub.mass_invariant M.b m,
    Hub.normalized (C ∘ M.y) m hc (X_ne_zero (R:=R)) (C M.u)]

end D7.Machine
