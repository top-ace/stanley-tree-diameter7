import D7.RowRecQuad

/-!
# Exhausting the three-row list at order two
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

variable {A B W V : Side} {p : ℕ}

theorem Narrow.second_three (e : Narrow A B W V 2 p) (m : A.card=3) : False := by
  have data := e.feasible
  rw [m] at data
  rcases Profiles.second_three data with ⟨a,g,_,cases⟩|⟨a,_,b,g,_,w,xs⟩
  · obtain ⟨hq,hu⟩ := extra_factors e g
    rcases cases with ⟨xs,spare⟩|⟨xs,spare⟩
    · obtain ⟨x,hx,cx⟩ := copies_one xs
      have ne := (e.remaining_pos (q:=x) (by rw [hx]; simp)).2
      rw [hx,Finset.prod_singleton,cx] at hq hu
      rcases eq_or_lt_of_le spare with one|zero
      · obtain ⟨t,_,ht⟩ := e.extra_one one
        rw [ht] at hq hu
        rw [show 3-2=1 by rfl,pow_one] at hu
        exact e.spare_cube m a hq hu
      · rw [(larger_empty g (by omega)).1,mul_one] at hq
        exact e.equal_cube m a ne hq
    · obtain ⟨x,hx,cx⟩ := copies_one xs
      rw [hx,Finset.prod_singleton,cx,(larger_empty g spare).1,mul_one] at hq hu
      rw [show 4-2=2 by rfl,pow_two] at hu
      rw [show 4=3+1 by rfl,pow_succ] at hq
      exact e.spare_cube m a hq hu
  · exact e.cancelled m a b g w xs

end D7.RowRec
