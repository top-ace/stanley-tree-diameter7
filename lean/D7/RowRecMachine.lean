import D7.CentralMachine
import D7.FlatShared
import D7.RowRecLow

/-!
# The first two scale coefficients at a zero child

Use the original open central expression. The identity for a child
is multiplied by the scale once before coefficient extraction. This
avoids division in the power-series ring.
-/

noncomputable section
open PowerSeries
namespace D7.RowRec

variable {R : Type} [CommRing R]

lemma first_mul (a b : R⟦X⟧) :
    coeff 1 (a*b) = constantCoeff a*coeff 1 b+coeff 1 a*constantCoeff b := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i a * coeff j b)]
  simp [Finset.sum_range_succ,coeff_zero_eq_constantCoeff]

lemma first_X (a : R⟦X⟧) : coeff 1 (X*a)=constantCoeff a := by
  simp

lemma second_X (a : R⟦X⟧) : coeff 2 (X*a)=coeff 1 a := by
  simp

def chains (q : ℕ → R) (c : Row) : R⟦X⟧ := (c.map (FD.linear q)).prod

lemma chains_constant (q : ℕ → R) (c : Row) : constantCoeff (chains q c)=1 := by
  simp [chains,FD.linear,map_multiset_prod,Multiset.map_map,Function.comp_def]

lemma chains_step (q : ℕ → R) (i : ℕ) (c : Row) :
    chains q (i ::ₘ c)=chains q c+X*(C (q i)*chains q c) := by
  rw [chains,Multiset.map_cons,Multiset.prod_cons,FD.linear,add_mul,one_mul,mul_assoc]
  rfl

lemma chains_first (q : ℕ → R) (c : Row) : coeff 1 (chains q c)=form q c := by
  induction c using Multiset.induction_on with
  | empty => simp [chains,form]
  | cons i c ih =>
    rw [chains_step,map_add,first_X,map_mul,constantCoeff_C,chains_constant,mul_one,ih]
    simp [form,add_comm]

def twoPick (q : ℕ → R) (c : Row) := coeff 2 (chains q c)

lemma pick_cons (q : ℕ → R) (i : ℕ) (c : Row) :
    twoPick q (i ::ₘ c)=twoPick q c+q i*form q c := by
  rw [twoPick,chains_step,map_add,second_X,coeff_C_mul,chains_first]
  rfl

lemma pick_empty (q : ℕ → R) : twoPick q 0=0 := by simp [twoPick,chains]

variable (M : Machine.Model R)

lemma zero_child_factor (c : Row) (hc : ∀ i ∈ c, 0 < i) :
    X * Machine.factor M (0,c) =
      Machine.scalar (Machine.shut M.u M.y (chains (Machine.terminal M) c)) +
        X * Machine.edge M * chains (Machine.terminal M) c := by
  let a := C (Hub.base M.b c)
  let P := Hub.bundle X (C M.u) (C ∘ M.y) c
  have hp : chains (Machine.terminal M) c=Machine.scalar a * Machine.turn P :=
    (Machine.norm_bundle M c hc).symm
  have he : Machine.scalar (X : R⟦X⟧)=X := PowerSeries.map_X _
  have hnorm : Machine.norm M (0,c)=Hub.base M.b c := by simp [Machine.norm,Hub.rate]
  rw [hp,Machine.pull,←Machine.specialize,Hub.phi_bundle,Machine.factor,hnorm,Hub.attached,
    ite_eq_left rfl,map_add Machine.turn,Machine.turn_C,map_mul Machine.turn,
    Machine.turn_edge]
  change X * (Machine.scalar a * (Machine.scalar _ + Machine.edge M*Machine.turn P)) =
    Machine.scalar (a*(X*_)) + X*Machine.edge M*(Machine.scalar a*Machine.turn P)
  rw [map_mul Machine.scalar,map_mul Machine.scalar,he]
  ring

lemma terminal_zero (i : ℕ) (hi : 0 < i) :
    Polynomial.constantCoeff (Machine.terminal M i)=0 := by
  simp [Machine.terminal,Machine.root,hi.ne]

lemma chain_forget (c : Row) (hc : ∀ i ∈ c, 0 < i) :
    PowerSeries.map Polynomial.constantCoeff (chains (Machine.terminal M) c)=1 := by
  rw [chains,map_multiset_prod]
  have he : (Multiset.map (PowerSeries.map Polynomial.constantCoeff)
      (c.map (FD.linear (Machine.terminal M))))=c.map (fun _ => 1) := by
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro i hi
    simp [FD.linear,terminal_zero M i (hc i hi)]
  rw [he,Multiset.map_const',Multiset.prod_replicate,one_pow]

def coord (i : ℕ) : R := M.y (i+1)*M.b i-M.u

lemma terminal_value (i : ℕ) (hi : 0 < i) : Hub.psi M.y (Machine.terminal M i)=coord M i := by
  have he : Machine.terminal M i=
      Polynomial.C (M.b i)*(Polynomial.X^(i+1)-Polynomial.C M.u*Polynomial.X^i) := by
    rw [Machine.terminal,Hub.edgeVar,Machine.root,pow_succ]
    ring
  rw [he,Hub.scalar,map_sub,Hub.scalar,Hub.psi,Hub.phi_power _ _ _ (Nat.succ_ne_zero _),
    Hub.phi_power _ _ _ hi.ne',coord]
  linear_combination -M.u*M.inv i hi

lemma read_form (c : Row) (hc : ∀ i ∈ c, 0 < i) :
    Hub.psi M.y (form (Machine.terminal M) c)=form (coord M) c := by
  rw [form,map_multiset_sum,Multiset.map_map,form]
  apply congrArg Multiset.sum
  exact Multiset.map_congr rfl (fun i hi => terminal_value M i (hc _ hi))

lemma factor_head (c : Row) (hc : ∀ i ∈ c, 0 < i) :
    constantCoeff (Machine.factor M (0,c)) =
      Polynomial.X+Polynomial.C (form (coord M) c) := by
  have he := congrArg (coeff 1) (zero_child_factor M c hc)
  rw [first_X,map_add,Machine.scalar,coeff_map,Machine.shut_eq,chain_forget M c hc,
    mul_one,map_add,first_X,constantCoeff_C,Machine.read,FD.lift_coeff,chains_first,
    LinearMap.toAddMonoidHom_coe,read_form M c hc,mul_assoc,first_X,map_mul,
    chains_constant,Machine.edge,constantCoeff_C,Hub.edgeVar,map_add] at he
  linear_combination he

lemma factor_next (c : Row) (hc : ∀ i ∈ c, 0 < i) :
    coeff 1 (Machine.factor M (0,c)) =
      Polynomial.C (Hub.psi M.y (twoPick (Machine.terminal M) c)) +
      Hub.edgeVar M.u * form (Machine.terminal M) c := by
  have he := congrArg (coeff 2) (zero_child_factor M c hc)
  rw [second_X,map_add,Machine.scalar,coeff_map,Machine.shut_eq,chain_forget M c hc,
    mul_one,map_add,second_X,coeff_C,ite_eq_right one_ne_zero,add_zero,Machine.read,
    FD.lift_coeff,mul_assoc,second_X,Machine.edge,coeff_C_mul,chains_first] at he
  exact he

end D7.RowRec
