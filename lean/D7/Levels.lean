import D7.Numerators

/-!
# Independence from the values of all large labels

The padded vectors give a linear extension to monomials of degrees
other than j. Only the original degree-j positive-label terms are
needed to identify the resulting partition sum.
-/

noncomputable section
open scoped Classical
open OrderDual
namespace D7.Cutoff
open Initial SeriesOps

variable {j : ℕ}

def capped (n : Mon) (d N : ℕ) : Positions j → ℕ
  | none => d
  | some i => max 1 (cap n i.val N)

def actual (n : Mon) (d : ℕ) : Positions j → ℕ
  | none => d
  | some i => value n i.val

lemma positive (n : Mon) {d : ℕ} (hd : 0<d) (N : ℕ) (i : Positions j) :
    0 < capped n d N i := by
  cases i <;> simp [capped,hd]

lemma unchanged {n : Mon} (hh : weight n = j) (hz : n (toDual 0) = 0)
    (d N : ℕ) (i : Positions j) :
    min N (capped n d N i) = min N (actual n d i) := by
  cases i with
  | none => rfl
  | some i =>
    have hn : value n i.val ≠ 0 := by
      intro he
      have h := multiplicity hh 0
      have e : (Finset.univ.filter (fun k : Fin j => value n k.val = 0)).Nonempty :=
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
      exact (Finset.card_pos.mpr e).ne' (h.trans hz)
    have h := has_of_lt (n:=n) (i:=i.val) (by rw [hh];exact i.isLt)
    rw [capped,actual,cap,ite_eq_left h]
    omega

def step (j h d N : ℕ) (n : Mon) :=
  kernel (j:=j) h (capped n d N) (useLevel N)

lemma low (h : ℕ) {d : ℕ} (hd : 0<d) {N : ℕ} (le : N≤h) (n : Mon) :
    step j h d N n = cumulant j h := no_level _ (positive n hd N) le

lemma high {h : ℕ} (hh : 0<h) (d N : ℕ) : ignores (step j h d N) N := by
  intro i hi n
  apply same_level _ _ _ _ hh
  intro u
  cases u with
  | none => rfl
  | some v => rw [capped,capped,cap_high hi]

def increment (j h d N : ℕ) (n : Mon) := step j h d (N+1) n - step j h d N n

lemma ignore_increment {h : ℕ} (hh : 0<h) (d N : ℕ) :
    ignores (increment j h d N) (N+1) := by
  intro i hi n
  rw [increment,increment,high hh _ _ i hi,high hh _ _ i (Nat.le_of_succ_le hi)]

lemma div_increment {h : ℕ} (hh : 0<h) (d N : ℕ) (n : Mon) :
    y (N+1) ∣ increment j h d N n := by
  have same : step j h d N n = kernel (j:=j) h (capped n d (N+1)) (useLevel N) := by
    apply same_level _ _ _ _ hh
    intro u
    cases u with
    | none => rfl
    | some v =>
      rw [capped,capped]
      have e := cap_down n v.val N
      omega
  rw [increment,same]
  exact div_kernel _ _ _

def valid (T : Table j) : Prop :=
  ∀ h ∈ T.roots, ∀ n ∈ (T.poly h).support, n (toDual 0)=0

lemma vector_weight (T : Table j) {h : ℕ} (hh : h ∈ T.roots)
    {n : Mon} (hn : n ∈ (T.poly h).support) : weight n = j :=
  T.length _ hh (MvPolynomial.mem_support_iff.mp hn)

def partitionSum (T : Table j) (d : ℕ) : PS :=
  ∑ h ∈ T.roots, ∑ n ∈ (T.poly h).support,
    MvPowerSeries.C ((T.poly h).coeff n) * bs n * kernel (j:=j) h (actual n d) Y

def layer (T : Table j) (d N : ℕ) : PS :=
  ∑ h ∈ T.roots, op (step j h d N) (T.poly h)

theorem eventually (T : Table j) (ht : valid T) (d : ℕ) :
    ∃ N, layer T d N = partitionSum T d := by
  let bound (h : ℕ) (n : Mon) := h + ∑ i : Positions j, actual n d i
  let M (h : ℕ) := (T.poly h).support.sup (bound h)
  let N := T.roots.sup M
  refine ⟨N,Finset.sum_congr rfl ?_⟩
  intro h hh
  rw [apply_op]
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  have hb : bound h n ≤ N :=
    le_trans (show bound h n ≤ M h from Finset.le_sup hn) (Finset.le_sup hh)
  exact (same_level _ _ _ _ (T.pos _ hh) (unchanged (vector_weight T hh hn)
    (ht h hh n hn) d N)).trans (saturated _ hb)

theorem layer_zero (T : Table j) {d : ℕ} (hd : 0<d) :
    layer T d 0 = basic (collect T) := by
  rw [layer,unmarked_table]
  apply Finset.sum_congr rfl
  intro h _
  rw [apply_op,Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ => by rw [low _ hd (Nat.zero_le _)]

theorem layer_sub (T : Table j) (d N : ℕ) :
    layer T d (N+1)-layer T d N = ∑ h ∈ T.roots, op (increment j h d N) (T.poly h) := by
  rw [layer,layer,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h _
  simp only [apply_op,←Finset.sum_sub_distrib,increment,mul_sub]

end D7.Cutoff
