import D7.RowRecDet

/-!
# Translation of the common variable

Shifting all the ratios by the same amount is a Taylor translation
in w. Any coefficient at the common upper degree bound is unchanged,
including when specialization lowers the degree.
-/

noncomputable section
open Polynomial OrderDual
namespace D7.RowRec
open SeriesOps (MP PS Invariant)

variable {R L : Type} [CommRing R] [CommRing L]

lemma centreDiff_map (e : R →+* L) (x : ℕ → R) (W U : Side) :
    (centreDiff x W U).map e=centreDiff (e ∘ x) W U := by
  rw [centreDiff,centreDiff,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
    map_C,map_C,←coeff_map e,←coeff_map e,specialize_full,specialize_full]

lemma discrepancy_map (φ : MP →+* R) (W U : Side) :
    (discrepancy W U).map (mapRingHom φ) =
      centreDiff (translatedZed (φ ∘ formalZed)) W U := by
  rw [discrepancy,centreDiff_map]
  have eq : mapRingHom φ ∘ translatedZed formalZed=translatedZed (φ ∘ formalZed) := by
    funext i
    simp [translatedZed]
  rw [eq]

lemma centreDiff_taylor (z : ℕ → R) (a : R) (W U : Side) :
    (centreDiff (translatedZed z) W U).map (taylorAlgHom a).toRingHom =
      centreDiff (translatedZed (fun i => z i+a)) W U := by
  rw [centreDiff_map]
  have eq : (taylorAlgHom a).toRingHom ∘ translatedZed z =
      translatedZed (fun i => z i+a) := by
    funext i
    change taylor a (X+C (z i))=X+C (z i+a)
    rw [map_add,taylor_X,taylor_C,map_add,add_assoc,add_comm (C a)]
  rw [eq]

lemma top_taylor {p : R[X]} (a : R) {n : ℕ} (h : p.natDegree≤n) :
    (taylor a p).coeff n=p.coeff n := by
  rcases lt_or_eq_of_le h with lt|rfl
  · rw [coeff_eq_zero_of_natDegree_lt lt,
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; exact lt)]
  have he := leadingCoeff_taylor a p
  rwa [leadingCoeff,leadingCoeff,natDegree_taylor] at he

def onSeries (z : ℕᵒᵈ → PS) : MP →+* PS := MvPolynomial.eval₂Hom MvPowerSeries.C z

lemma series_formula (z : ℕᵒᵈ → PS) (W U : Side) (d : ℕ) :
    ((discrepancy W U).coeff d).map (onSeries z) =
      (centreDiff (translatedZed (fun i => z (toDual i))) W U).coeff d := by
  have he := congrArg (fun P : Polynomial (Polynomial PS) => P.coeff d)
    (discrepancy_map (onSeries z) W U)
  have k : onSeries z ∘ formalZed=fun i => z (toDual i) := funext fun _ =>
    MvPolynomial.eval₂Hom_X' _ _ _
  rw [coeff_map,k] at he
  exact he

lemma discrepancy_invariant (W U : Side) (d n : ℕ)
    (le : ((discrepancy W U).coeff d).natDegree≤n) :
    Invariant (((discrepancy W U).coeff d).coeff n) := by
  intro z a
  let P := (discrepancy W U).coeff d
  have e : P.map (onSeries (fun i => z i+a)) = taylor a (P.map (onSeries z)) := by
    unfold P
    rw [series_formula,series_formula,←centreDiff_taylor (fun i => z (toDual i)) a,coeff_map]
    rfl
  change onSeries _ (P.coeff n) = onSeries z (P.coeff n)
  rw [←coeff_map,←coeff_map,e,top_taylor _ (natDegree_map_le.trans le)]

end D7.RowRec
