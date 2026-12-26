import D7.RowRecStarTriple

/-!
# Isolate columns from the full times truncated product

Lower jets of the isolate factor are enough to force lower jets of
the truncated factor. No bound involving the length of the truncated
side is needed.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {A B U V : Side} {z : ℕ → ℚ} {h b : ℕ}

lemma initial_product_dvd {P Q R S : Bi} (nz : jet 0 Q≠0)
    (e : P*R+Q*S=0) (low : Before h R) :
    jet 0 Q ∣ jet 0 P*jet h R := by
  have l : Before h S := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro lt
      have r : Before i R := fun j hj => low j (hj.trans lt)
      have s : Before i S := fun j hj => ih j hj (hj.trans lt)
      have a := congrArg (jet i) e
      rw [jet_add,jet_start r,jet_start s,jet_zero,low i lt,mul_zero,zero_add] at a
      exact (mul_eq_zero.mp a).resolve_left nz
  have a := congrArg (jet h) e
  rw [jet_add,jet_start low,jet_start l,jet_zero] at a
  exact ⟨-jet h S,by rw [mul_neg];exact eq_neg_of_add_eq_zero_left a⟩

lemma star_product_jet (same : profile B=profile V) (hk : 0<h) (low : earlier z B V h)
    (eq : G labels A * F b labels B=G labels U * F b labels V) :
    base (profile B) ∣ (base (profile A)).divX * column (profile B) h (entries z B V h) := by
  let op := transform (displacement z) b
  have k : trim z (input z A)*op (input z B)=trim z (input z U)*op (input z V) := by
    have t := congrArg (Polynomial.map (atLabels (direction z))) eq
    simp only [Polynomial.map_mul,labels_G,labels_F] at t
    have u := congrArg (fun p : Bi => p.comp (X-1)) t
    rw [mul_comp,mul_comp,←trim_G,←trim_G,F,F,translate_transform,translate_transform] at u
    exact u
  have e : trim z (input z A)*op (input z B-input z V) +
      op (input z V)*(trim z (input z A)-trim z (input z U))=0 := by
    rw [map_sub]
    linear_combination k
  have b₀ : jet 0 (op (input z V))=base (profile B) := by
    rw [first_transform z b 0 _ (fun _ h => by omega),jet_base,same]
  have l := jet_before same low
  have t : Before h (op (input z B-input z V)) := fun i hi =>
    (first_transform z b i _ (fun j hj => l j (hj.trans hi))).trans (l i hi)
  have d := initial_product_dvd (by rw [b₀];exact (base_monic _).ne_zero) e t
  rw [b₀,trim_base,first_transform z b h _ l,normalized_jet same hk low] at d
  exact d

theorem star_product_column (pos : ∀ k ∈ profile A, 0<k) (nonempty : 0<A.card)
    (same : profile B=profile V) (hk : 3≤h) (low : earlier z B V h)
    (eq : G labels A * F b labels B=G labels U * F b labels V) :
    ∀ p, change z B V h p=0 := by
  have q := star_product_jet same (by omega : 0<h) low eq
  have a : 0<(profile A).card := by rw [profile_card];exact nonempty
  have r := long_column_zero a pos hk (entries_support same low) q
  intro p
  exact (mul_eq_zero.mp (r p)).resolve_left (scalar_ne (by omega))

end D7.RowRec
