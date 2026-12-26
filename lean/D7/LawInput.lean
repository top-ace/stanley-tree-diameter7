import D7.LawEarliest

/-! # The actual signed subrow table as a homogeneous input -/
noncomputable section
open scoped Classical
open MvPolynomial
namespace D7.Arc
open Trunk Pole Deck SeriesOps Initial

def piece (h : ℕ) (a : Tag) : MP :=
  if a.1=h then monomial (vec a.2) 1 else 0
def encode (A : Bag) (h : ℕ) := (A.map (piece h)).sum
def indices (A B : Bag) := ((A+B).map Prod.fst).toFinset

lemma encode_add (a : Tag) (A : Bag) (h : ℕ) :
    encode (a ::ₘ A) h=piece h a+encode A h := by
  rw [encode,Multiset.map_cons,Multiset.sum_cons,encode]

lemma encode_count (A : Bag) (h : ℕ) (L : Row) :
    (encode A h).coeff (vec L)=A.count (h,L) := by
  induction A using Multiset.induction_on with
  | empty => simp [encode]
  | cons a A ih =>
    rw [encode_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ih,Multiset.count_cons,Nat.cast_add,piece,add_comm]
    by_cases g : h=a.1
    · subst h
      rw [ite_eq_left rfl,coeff_monomial]
      simp only [vec_inj.eq_iff]
      by_cases n : L=a.2
      · simp [n]
      simp [n,Ne.symm n,Prod.ext_iff]
    rw [ite_eq_right (Ne.symm g),AddMonoidAlgebra.coeff_zero,ite_eq_right (fun e => g (congrArg Prod.fst e))]
    simp

variable {j h : ℕ} {A B : Bag}

lemma encode_degree (e : Layer j A) (h : ℕ) : (encode A h).IsHomogeneous j := by
  induction A using Multiset.induction_on with
  | empty => simpa [encode] using isHomogeneous_zero ℕᵒᵈ ℚ j
  | cons a A ih =>
    rw [encode_add]
    apply IsHomogeneous.add _ (ih (fun x t => e _ (Multiset.mem_cons_of_mem t)))
    intro d hd
    rw [piece] at hd
    split at hd
    · rw [coeff_monomial] at hd
      have eq : vec a.2=d := by_contra fun ne => hd (ite_eq_right ne)
      rw [←eq]
      exact (vec_card _).trans (e _ (Multiset.mem_cons_self ..)).2.2
    exact (hd (by simp)).elim

lemma as_input (l : Layer j A) (r : Layer j B) (ne : A≠B) :
    ∃ T : Table j, T.roots=indices A B ∧ T.poly=fun h => encode A h-encode B h := by
  have g : ∀ h, h∈indices A B ↔ ∃ a∈A+B, a.1=h :=
    fun _ => Multiset.mem_toFinset.trans Multiset.mem_map
  have x : ∃ a, A.count a≠B.count a := by
    by_contra! q
    exact ne (Multiset.ext.mpr q)
  obtain ⟨a,ha⟩ := x
  have t : a∈A+B := by
    by_contra w
    have b := not_or.mp (mt Multiset.mem_add.mpr w)
    exact ha ((Multiset.count_eq_zero.mpr b.1).trans (Multiset.count_eq_zero.mpr b.2).symm)
  refine ⟨⟨indices A B,(fun h => encode A h-encode B h),?_,?_,
    (fun _ _ => (encode_degree l _).sub (encode_degree r _))⟩,rfl,rfl⟩
  · intro h hh
    obtain ⟨u,hu,rfl⟩ := (g _).mp hh
    exact (Seat.layer_plus l r u hu).1
  refine ⟨a.1,(g _).mpr ⟨a,t,rfl⟩,?_⟩
  intro z
  have e := congrArg (fun w : MP => w.coeff (vec a.2)) (sub_eq_zero.mp z)
  rw [encode_count,encode_count,Prod.mk.eta] at e
  exact ha (Nat.cast_injective (R:=ℚ) e)

end D7.Arc
