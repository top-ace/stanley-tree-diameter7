import D7.ZeroStarPassive
import D7.RowRecStarResidue
import D7.ZeroSquareMinor

/-!
# First coefficients and the logarithmic second coefficient

The unselected product is compared through order two, keeping the
row-dependent part of its logarithmic second coefficient explicit.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {K : Type} [Field K] (y z a : K) {s t u v : Trunk.Side}

def rowSecond (s : Trunk.Side) :=
  ((zeroRows s).map (mixSecond y z (mixLeft y 0) (mixRight y a 0))).sum

lemma linear_sum (i : Fin 3) (h : widths s=widths u)
    (hs : ∀ p, bucket s p=bucket u p) :
    ((zeroRows s).map (mixFirst y z (mixLeft y i) (mixRight y a i))).sum =
    ((zeroRows u).map (mixFirst y z (mixLeft y i) (mixRight y a i))).sum := by
  let f := mixLeft y i
  let g := mixRight y a i
  let S := (widths s).toFinset
  have inc (s : Trunk.Side) : ∀ c ∈ zeroRows s, c.card ∈ (widths s).toFinset :=
    fun c hc => Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨c,hc,rfl⟩)
  rw [grouped_values _ S _ (inc s),grouped_values (zeroRows u) S _ (by unfold S;rw [h];exact inc u)]
  apply Finset.sum_congr rfl
  intro p _
  have k (w : Trunk.Side) :
      ((RowRec.group (zeroRows w) p).map (mixFirst y z f g)).sum =
      (widths w).count p • (mixA y f g p / mixBase y f g p) +
        (mixB y f g p / mixBase y f g p)*labelSum z (bucket w p) := by
    let l := mixA y f g p / mixBase y f g p
    let r := mixB y f g p / mixBase y f g p
    have e : (RowRec.group (zeroRows w) p).map (mixFirst y z f g) =
        (RowRec.group (zeroRows w) p).map fun c =>
          l+r*labelSum z c+0*labelSum (z^2) c+0*labelSum z c^2 := by
      apply Multiset.map_congr rfl
      intro c hc
      rw [mixFirst,←(Multiset.mem_filter.mp hc).2]
      unfold l r
      ring
    rw [e,row_series_total,zero_mul,zero_mul,add_zero,add_zero]
    rfl
  exact (k s).trans (by rw [h,hs];exact (k u).symm)

lemma dark_terms (h : AllRegular y a) (s : Trunk.Side) (i : Fin 3) :
    TwoTerms (darkPart y z a (zeroRows s) i)
      (((widths s).map (mixBase y (mixLeft y i) (mixRight y a i))).prod)
      (((zeroRows s).map (mixFirst y z (mixLeft y i) (mixRight y a i))).sum)
      (((zeroRows s).map (mixSecond y z (mixLeft y i) (mixRight y a i))).sum) := by
  rw [widths,Multiset.map_map]
  exact two_terms_prod _ (b:=fun c : Row => mixBase y (mixLeft y i) (mixRight y a i) c.card)
    (fun c hc => terms_mixture y z _ _ h.1 c (mix_base_ne _ _ h i _ (zero_row_positive hc)))

lemma dark_initial (h : AllRegular y a) (w : widths s=widths u)
    (hs : ∀ p, bucket s p=bucket u p) (i : Fin 3) :
    firstJet (darkPart y z a (zeroRows s) i) =
      firstJet (darkPart y z a (zeroRows u) i) := by
  have l := dark_terms y z a h s i
  have r := dark_terms y z a h u i
  rw [w,linear_sum y z a i w hs] at l
  ext
  · rw [(firstJet_coeff _).1,(firstJet_coeff _).1,l.base,r.base]
  rw [(firstJet_coeff _).2,(firstJet_coeff _).2,l.slope,r.slope]

lemma dark_log_change (h : AllRegular y a) (w : widths s=widths u)
    (hs : ∀ p, bucket s p=bucket u p) :
    2*((darkPart y z a (zeroRows s) 0).coeff 2-(darkPart y z a (zeroRows u) 0).coeff 2) =
      (darkPart y z a (zeroRows s) 0).coeff 0*(rowSecond y z a s-rowSecond y z a u) := by
  have l := dark_terms y z a h s 0
  have r := dark_terms y z a h u 0
  rw [w,linear_sum y z a 0 w hs] at l
  rw [l.base,rowSecond,rowSecond]
  linear_combination l.twice-r.twice

lemma only_dark (ht : effective t=0) :
    leftState X X (C y) (C z) ((1+X)*C a) t = darkPart y z a (zeroRows t) 0 ∧
    rightState X X (C y) (C z) ((1+X)*C a) t = (C z)^leaves t*darkPart y z a (zeroRows t) 1 := by
  obtain ⟨p,d⟩ := effective_zero ht
  have k (c : Row) :
      darkTerm X X (C y) (C z) ((1+X)*C a) 1 X c =
        mixture y z (mixLeft y 0) (mixRight y a 0) c := by
    simp [darkTerm,mixture,mixLeft,mixRight,regular_series,dark_series]
    ring
  have l (c : Row) :
      darkTerm X X (C y) (C z) ((1+X)*C a) (C y) X c =
        mixture y z (mixLeft y 1) (mixRight y a 1) c := by
    simp [darkTerm,mixture,mixLeft,mixRight,regular_series,dark_series]
    ring
  simp only [leftState,rightState,ordinaryTerm,ht,p,d,pow_zero,Multiset.map_zero,
    Multiset.prod_zero,terminalProd,one_mul,darkPart,funext k,funext l,and_self]

end D7.Zero
