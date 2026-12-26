import D7.RowRecFeasible

/-!
# The distinguished fraction and the full-cost comparison

After cancelling the nonzero scalar at the unique moving position,
the numerator is exactly the quotient obtained by deleting h copies.
At full cost, the common factor U can be cancelled directly in the
cross equation. No extra coprimality hypothesis is required.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

def Flow (D N Q U : Poly) : Prop :=
  U.Monic ∧ eval 0 Q≠0 ∧ U ∣ Q ∧ ∃ j : ℚ, ∃ Z : Poly, U ∣ Z ∧
    N*(Q-C (eval 0 Q))=D*(C (eval 0 Q*j)-Z)

def Forced (D N Q U : Poly) : Prop :=
  D ∣ Q-C (eval 0 Q) ∧ ∃ c : ℚ, c≠0 ∧ U=D+C c*N

variable {D N Q U : Poly}

lemma Flow.cancel {R : Poly} (e : Flow (R*D) (R*N) Q U) (hr : R≠0) : Flow D N Q U := by
  obtain ⟨h₁,h₂,h₃,j,Z,h₄,h₅⟩ := e
  rw [mul_assoc,mul_assoc,mul_right_inj' hr] at h₅
  exact ⟨h₁,h₂,h₃,j,Z,h₄,h₅⟩

lemma Flow.short (e : Flow D N Q U) (hd : D.Monic) (hn : N ≠ 0) (lt : N.natDegree<D.natDegree) :
    U.natDegree≤D.natDegree := by
  obtain ⟨_,hb,hq,_,_,hz,h⟩ := e
  exact Low.cost_bound hd hn lt hb hq hz h

lemma Flow.unit (e : Flow D 1 Q U) : D ∣ Q-C (eval 0 Q) := by
  obtain ⟨_,_,_,_,_,_,h⟩ := e
  rw [one_mul] at h
  exact ⟨_,h⟩

theorem Flow.full (e : Flow D N Q U) (hd : D.Monic) (hn : N ≠ 0)
    (lt : N.natDegree<D.natDegree) (deg : U.natDegree=D.natDegree) : Forced D N Q U := by
  obtain ⟨hu,hb,hq,j,Z,hz,h⟩ := e
  have hlow := Low.projected_nonzero hd hn lt j
  have hdeg := Low.projected_degree lt j
  have htop := Low.projected_leading hd lt j
  obtain ⟨p,hp⟩ := Low.projected_divisibility hb hq hz h
  rw [hp] at hlow hdeg htop
  have hp₀ := right_ne_zero_of_mul hlow
  rw [natDegree_mul hu.ne_zero hp₀,deg] at hdeg
  have hconst := eq_C_of_natDegree_eq_zero (p:=p) (by omega)
  rw [hconst,coeff_mul_C,←deg,hu.coeff_natDegree,one_mul] at htop
  rw [hconst,htop] at hp
  have hj : j≠0 := by
    intro eq
    rw [eq,map_zero,zero_mul,add_zero,mul_zero] at hp
    exact hn hp
  constructor
  · obtain ⟨R,hR⟩ := dvd_sub (dvd_mul_of_dvd_right hq (C j)) hz
    have he : C j*(Q-C (eval 0 Q))=D*R := by
      apply mul_left_cancel₀ hu.ne_zero
      rw [map_mul] at h
      linear_combination h - (Q-C (eval 0 Q))*hp + D*hR
    exact (Low.constant_unit hj).dvd_mul_left.mp ⟨_,he⟩
  · refine ⟨j⁻¹,inv_ne_zero hj,?_⟩
    have hh : C j⁻¹*C j=(1:Poly) := by rw [←map_mul,inv_mul_cancel₀ hj,map_one]
    linear_combination -C j⁻¹*hp + (D-U)*hh

variable {A B W V : Side} {h p : ℕ}

def unusedPolynomial (B V : Side) (h : ℕ) :=
  residual (profile B) h (movingSide B V h)

lemma Narrow.residual_cost (e : Narrow A B W V h p) :
    ∀ q∈movingSide B V h, h≤(profile B).count q :=
  fun _ hq => moving_cost (fun z => (e.data.relation e.order z).right) hq

lemma Narrow.unused_eq (e : Narrow A B W V h p) :
    unusedPolynomial B V h * (∏ q ∈ movingSide B V h, lin q^h) = base (profile B) :=
  residual_factor (moving_sub _ _) e.residual_cost

lemma Narrow.unused_degree (e : Narrow A B W V h p) :
    (unusedPolynomial B V h).natDegree+h*((copies B V h p).length+mark (movingSide B V h) p)=B.card := by
  rw [copies_length,remaining,card_mark,←profile_card B]
  exact residual_degree (moving_sub _ _) e.residual_cost

lemma Narrow.single_column (e : Narrow A B W V h p) (z : Vector) :
    column (profile A) h (differences A W h z) =
      C (differences A W h z p)*kernel (profile A) h p := by
  rw [column,Finset.sum_eq_single_of_mem p (Multiset.mem_toFinset.mpr (moving_mem.mp e.onLeft).1)]
  intro q _ ne
  rw [e.first_zero ne z,map_zero,zero_mul]

theorem Narrow.flow (e : Narrow A B W V h p) :
    Flow (base (profile A)).divX (kernel (profile A) h p).divX
      (base (profile B)) (unusedPolynomial B V h) := by
  obtain ⟨_,z,hn⟩ := moving_mem.mp e.onLeft
  let a := differences A W h z p
  let g := differences B V h z
  let b := eval 0 (base (profile B))
  have he := Relation.cleared (e.data.sizes e.order) (e.data.relation e.order z)
  change (column (profile A) h (differences A W h z)).divX *
      (base (profile B)-C b)=(base (profile A)).divX *
      (C (b*offset (profile B) h g)-column (profile B) h g) at he
  rw [e.single_column z,divX_C_mul] at he
  have hu : unusedPolynomial B V h ∣ column (profile B) h g := by
    apply residual_divides (moving_sub _ _) e.residual_cost
    intro q off
    by_contra bad
    have hc : h≤(profile B).count q :=
      le_of_not_gt (fun lt => bad ((e.data.relation e.order z).right q lt))
    exact off (moving_mem.mpr ⟨Multiset.count_pos.mp ((e.data.sizes e.order).pos.trans_le hc),z,bad⟩)
  refine ⟨residual_monic _ _ _,base_at_zero e.data.positiveB,⟨_,e.unused_eq.symm⟩,
    a⁻¹*offset (profile B) h g,C a⁻¹*column (profile B) h g,dvd_mul_of_dvd_right hu _,?_⟩
  have ha : C a⁻¹*C a=(1:Poly) := by rw [←map_mul,inv_mul_cancel₀ hn,map_one]
  change (kernel (profile A) h p).divX * (base (profile B)-C b) =
    (base (profile A)).divX*(C (b*(a⁻¹*offset (profile B) h g))-C a⁻¹*column (profile B) h g)
  change C a * (kernel (profile A) h p).divX * _ = _ at he
  simp only [map_mul] at he ⊢
  linear_combination C a⁻¹*he - (kernel (profile A) h p).divX*(base (profile B)-C b)*ha

end D7.RowRec
