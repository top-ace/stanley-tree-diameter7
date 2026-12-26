import D7.RowRecInteraction

/-!
# The algebraic obstruction obtained from two pairs of actual sides

The arrays f and g describe the first two alignments. The array c
belongs to the combined profile. T denotes the first changing sum.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

structure Obstruction (L : Multiset ℕ) (j l : ℕ) (f g c : ℕ → ℚ) (T : Poly) : Prop where
  positive : ∀ p ∈ L, 0<p
  mixed : Mixed L
  start : 0<j
  order : j≤l
  limit : j+l<L.card
  left : supported L j f
  right : supported L l g
  both : supported (L+L) (j+l) c
  single : ∀ p, L.count p=1 → c p=0
  visibleF : (column L j f).divX ≠ 0
  visibleG : (column L l g).divX ≠ 0
  total : base L*T = column (L+L) (j+l) c + column L j f * column L l g
  cross : (base L).divX*T.divX = (column L j f).divX * (column L l g).divX

theorem obstruction_of_rows {A B U V : Side} {z : ℕ → ℚ} {j l : ℕ}
    (e : EqualData A B U V) (hj : First z A U j) (hl : First z A V l) (le : j≤l) :
    Obstruction (profile A) j l (entries z A U j) (entries z A V l)
      (entries z (A+B) (U+V) (j+l)) (leadSum z A B U V (j+l)) where
  positive := e.positive
  mixed := e.mixed
  start := hj.1
  order := le
  limit := interaction_order e hj hl
  left := entries_support e.equalU hj.2.1
  right := entries_support e.equalV hl.2.1
  both := by
    have h := entries_support e.total (all_low e hj hl).2
    rw [profile_add,←e.equalB] at h
    exact h
  single := by
    intro p hp
    rw [entries,change,values,values,e.singles p hp,sub_self,mul_zero]
  visibleF := first_visible e.equalU e.mixed hj
  visibleG := first_visible e.equalV e.mixed hl
  total := initial_identity e hj hl
  cross := initial_cross e hj hl

lemma include_zero (z : ℕ → ℚ) (A : Side) :
    (input z A).map (evalRingHom 1) = full (fun i => 1+z i) A := by
  rw [input,specialize_full]
  congr 1
  funext i
  change eval 1 (direction z i)=_
  simp [direction,displacement,eval_mul]

lemma curve_detects {A U V : Side} (left : A≠U) (right : A≠V) :
    ∃ z : ℕ → ℚ, input z A ≠ input z U ∧ input z A ≠ input z V := by
  by_contra! bad
  have vanish (r : ℚ) :
      ((full curve A-full curve U)*(full curve A-full curve V)).map (evalRingHom r)=0 := by
    rw [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_sub,full_curve_at,full_curve_at,
      full_curve_at]
    let z := fun i : ℕ => r^i-1
    have change (W : Side) : (input z W).map (evalRingHom 1) = full (fun i => r^i) W := by
      rw [include_zero,show (fun i => 1+z i)=(fun i => r^i) by funext i; unfold z; ring]
    rw [←change,←change,←change]
    by_cases h : input z A=input z U
    · rw [h,sub_self,zero_mul]
    · rw [bad z h,sub_self,mul_zero]
  have hz : (full curve A-full curve U)*(full curve A-full curve V)=0 := by
    ext1
    apply Finsupp.ext
    intro i
    apply Polynomial.funext
    intro r
    change evalRingHom r (((full curve A-full curve U)*(full curve A-full curve V)).coeff i) =
      evalRingHom r ((0 : Bi).coeff i)
    rw [←coeff_map,vanish,coeff_zero,coeff_zero,map_zero]
  have inj : Function.Injective (full curve) := product_injective.comp
    (Multiset.map_injective curve_injective)
  exact mul_ne_zero (sub_ne_zero.mpr (inj.ne left)) (sub_ne_zero.mpr (inj.ne right)) hz

theorem obstruction_exists {A B U V : Side} (e : EqualData A B U V) (left : A≠U) (right : A≠V) :
    ∃ j l f g c T, Obstruction (profile A) j l f g c T := by
  obtain ⟨z,hu,hv⟩ := curve_detects left right
  obtain ⟨j,hj⟩ := input_diff e.equalU hu
  obtain ⟨l,hl⟩ := input_diff e.equalV hv
  rcases le_total j l with le|le
  · exact ⟨_,_,_,_,_,_,obstruction_of_rows e hj hl le⟩
  · exact ⟨_,_,_,_,_,_,obstruction_of_rows e.swap hl hj le⟩

end D7.RowRec
