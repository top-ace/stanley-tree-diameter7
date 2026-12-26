import D7.RowRecStarDivide
import D7.ZeroStarData
import D7.ZeroSquareTotal

/-!
# Separating the isolate rows using their quadratic observations

Only directions of the form i ↦ r^i are needed. The existing square
polynomial gives exactly the quadratic moment along each such
direction. Higher moments then follow from the product.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open Trunk (leaves zeroRows)
open D7.Zero (squareRows)

variable {A B U V : Side} {s t u v : Trunk.Side} {b : ℕ}

lemma star_quadratic (r : ℚ) (B : Side) (p : ℕ) :
    moment (values (fun i => r^i) B p) 2=eval r (squareRows B p) := by
  rw [moment,values,Multiset.map_map,squareRows]
  change _=evalRingHom r _
  rw [map_multiset_sum,Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro c _
  rw [Function.comp_apply,Function.comp_apply,map_pow]
  exact congrArg (·^2) (curve_at r c).symm

theorem star_full_separation (pos : ∀ k ∈ profile A, 0<k) (nonempty : 0<A.card)
    (same : profile B=profile V)
    (first : ∀ p, (group B p).sum=(group V p).sum)
    (sq : ∀ p, squareRows B p=squareRows V p)
    (eq : G labels A * F b labels B=G labels U * F b labels V) : B=V := by
  apply groups_injective
  intro p
  apply separate_rows
  intro r
  let z : ℕ → ℚ := fun i => r^i
  have all (h : ℕ) : 0<h → ∀ j, change z B V h j=0 := by
    induction h using Nat.strong_induction_on with
    | ind h ih =>
      intro ph
      by_cases high : 3≤h
      · exact star_product_column pos nonempty same high (fun i pi hi => ih i hi pi) eq
      have alt : h=1 ∨ h=2 := by omega
      rcases alt with rfl|rfl
      · exact first_from_labels z first
      intro j
      rw [change,show z=(fun i => r^i) from rfl,star_quadratic,star_quadratic,sq,sub_self]
  change values z B p=values z V p
  apply moments_determine
  · rw [values_card,values_card,same]
  exact fun h ph _ => sub_eq_zero.mp (all h ph p)

theorem star_far (e : D7.Zero.Spoked s t u v) (ht : zeroRows t≠0)
    (sq : ∀ p, squareRows (zeroRows t) p=squareRows (zeroRows v) p) :
    zeroRows t=zeroRows v := by
  have k := star_factors e.toOne
  rw [show leaves t=leaves v from congrArg Prod.snd (e.mark ht)] at k
  exact star_full_separation (Trunk.widths_positive s) (Multiset.card_pos.mpr e.present)
    e.isolates e.away sq k

end D7.RowRec
