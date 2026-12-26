import D7.RowRecNoChange
import D7.CoreOne

/-!
# Returning equal reciprocal sums to the positive subrow tables

The pooled incidence table controls the first free coefficient.
No individual type matching is needed to begin at layer zero.
-/

noncomputable section
namespace D7.RowRec
open Trunk (zeroRows allChildren)
open Deck (bright slice)

variable {s t u v : Trunk.Side}

lemma first_free_zero (e : MixedData s t u v) : Seat.coeffFree 1 s t u v=0 := by
  let _ := Pole.char0
  exact PowerSeries.X_pow_dvd_iff.mp (Machine.free_first Symbol.model e.total.low).1 1 (by decide)

theorem MixedData.equal_bright (e : MixedData s t u v) (plain : PlainLaw) (law : CommonLaw)
    (diff : zeroRows s≠zeroRows t)
    (eq : weight (profile (zeroRows s))=weight (profile (zeroRows t))) :
    bright s=bright u ∧ bright t=bright v := by
  obtain ⟨r,q⟩ := e.ready
  obtain ⟨l,k⟩ := e.bare
  obtain ⟨hs,ht⟩ := e.nonempty
  apply Seat.solve_regular e.trees e.left e.right r q e.total
  intro j a b
  obtain ⟨line,h⟩ := Seat.first_mixed e.trees e.left e.right r q e.total a.1 b
  have x := Pole.slice_layer (Machine.bright_valid s) j
  have y := Pole.slice_layer (Machine.bright_valid u) j
  rcases eq_zero_or_pos j with rfl|pos
  · rw [zero_add,first_free_zero e] at h
    exact equal_mixed_zero plain law l k ht diff x y a.2 h
  exact equal_mixed_positive law l k hs ht diff eq line ⟨x,y,pos⟩ a.2 h

theorem MixedData.equal_children (e : MixedData s t u v) (plain : PlainLaw) (law : CommonLaw)
    (diff : zeroRows s≠zeroRows t)
    (eq : weight (profile (zeroRows s))=weight (profile (zeroRows t))) :
    allChildren s t=allChildren u v := by
  obtain ⟨a,b⟩ := e.equal_bright plain law diff eq
  exact Seat.child_eq e.left e.right (by rw [Seat.all,Seat.all,a,b])

end D7.RowRec
