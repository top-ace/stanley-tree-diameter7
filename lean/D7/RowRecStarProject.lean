import D7.RowRecStarNewton

/-!
# Recovering the last missing row moment

At the row count, each Newton step moves one power of X onto one
copy of the same test vector. All other terms are already fixed by
the truncated product. This avoids a formula for the leading scalar.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open D7.Zero (terminalSeries)

variable {A U : Side} {m : ℕ}

lemma Agree.last_projection (h : Agree A U m) (z : ℚ) (n : ℕ) (L : List Vector)
    (le : n+L.length≤m) (eq : sampleCoeff A z 1 n L=sampleCoeff U z 1 n L) :
    mass A (multiForm (List.replicate n (starDirection z 1) ++ L))=
      mass U (multiForm (List.replicate n (starDirection z 1) ++ L)) := by
  induction n generalizing L with
  | zero => simpa only [sample_power,List.replicate_zero,List.nil_append] using eq
  | succ n ih =>
    have k := ih (starDirection z 1::L) (by rw [List.length_cons];omega)
      (h.raise_sample z n L le eq)
    have r : List.replicate (n+1) (starDirection z 1) ++ L =
        List.replicate n (starDirection z 1) ++ (starDirection z 1::L) := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [r]
    exact k

lemma star_projection (v : Vector) (n : ℕ) (A : Side) :
    mass A (multiForm (List.replicate n v)) = rowMoment A v n := by
  rw [mass,rowMoment,moment,Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro c _
  simp [multiForm]

lemma terminal_projection (h : Agree A U m) (z : ℚ)
    (e : X^(m+1) ∣ ((A.map (terminalSeries 1 z)).sum-(U.map (terminalSeries 1 z)).sum)) :
    rowMoment A (fun i => z^i) m=rowMoment U (fun i => z^i) m := by
  have k := X_pow_dvd_iff.mp e m (by omega)
  rw [coeff_sub,sub_eq_zero] at k
  have d : sampleCoeff A z 1 m []=sampleCoeff U z 1 m [] := by
    simpa only [sample_empty,pow_one] using k
  have a := h.last_projection z m [] (by simp) d
  rw [List.append_nil,star_projection,star_projection,show starDirection z 1=(fun i => z^i) by
    funext i;rw [starDirection,pow_one]] at a
  exact a

lemma separate_above (e : ∀ r : ℚ, 1<r →
    A.map (form (fun i => r^i))=U.map (form (fun i => r^i))) : A=U := by
  apply Multiset.map_injective curve_injective
  apply product_injective
  change full curve A=full curve U
  ext1
  apply Finsupp.ext
  intro n
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (1:ℚ)).mono
  intro r hr
  change evalRingHom r ((full curve A).coeff n)=evalRingHom r ((full curve U).coeff n)
  rw [←coeff_map,←coeff_map,full_curve_at,full_curve_at,full,full,e r hr]

theorem star_moments (A U : Side) (eq : A.card=U.card) (_q : 2≤A.card)
    (h : G labels A=G labels U)
    (variation : ∀ z : ℚ, 1<z →
      X^(A.card+1) ∣ ((A.map (terminalSeries 1 z)).sum-(U.map (terminalSeries 1 z)).sum)) :
    A=U := by
  apply separate_above
  intro z hz
  apply moments_determine
  · rw [Multiset.card_map,Multiset.card_map,eq]
  intro n _ hn
  rw [Multiset.card_map] at hn
  rcases hn.eq_or_lt with rfl|lt
  · exact terminal_projection (G_entries rfl eq.symm h) z (variation z hz)
  exact G_lower eq h (fun i => z^i) n (by omega) lt

end D7.RowRec
