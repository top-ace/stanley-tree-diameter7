import D7.ZeroMarkShares

/-!
# The first incidence identity with the actual centre weights

The weights Wₐ and Wᵦ include the configuration selecting both
centres. Their difference cancels that configuration. Conditional
on the centre, a child contributes either φ or ψ; hence its weight is
the total times φ minus the corresponding centre weight times H.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk DualNumber

variable {K : Type} [Field K] (y z a : K)

def totalW (s t : Trunk.Side) :=
  plain y a s * plain y a t +
    a * (chosen y s * plain y a t + plain y a s * chosen y t - chosen y s * chosen y t)

def centreW (s t : Trunk.Side) := a * chosen y s * (plain y a t - chosen y t)

def childW (s t : Trunk.Side) (p : ℕ) :=
  totalW y a s t * phi y a p - centreW y a s t * gap y a p

def incidenceSum (s t : Trunk.Side) :=
  centreW y a s t * centreSum y z s + centreW y a t s * centreSum y z t +
    rowWeight z (childW y a s t) s + rowWeight z (childW y a t s) t

def compressed (s t : Trunk.Side) :=
  totalW y a s t * (rowWeight z (phi y a) s + rowWeight z (phi y a) t) +
    centreW y a s t * residualSum y z a s + centreW y a t s * residualSum y z a t

lemma totalW_swap (s t : Trunk.Side) : totalW y a s t = totalW y a t s := by
  unfold totalW
  ring

theorem centre_difference (s t : Trunk.Side) :
    centreW y a s t - centreW y a t s =
      a * (chosen y s * plain y a t - chosen y t * plain y a s) := by
  unfold centreW
  ring

lemma conditional_child (s t : Trunk.Side) (p : ℕ) :
    childW y a s t p =
      (totalW y a s t - centreW y a s t) * phi y a p + centreW y a s t * psi y p := by
  rw [childW,gap]
  ring

lemma row_weight_scale (r : K) (f : ℕ → K) (s : Trunk.Side) :
    rowWeight z (fun p => r*f p) s = r*rowWeight z f s := by
  rw [rowWeight,rowWeight]
  simp only [mul_assoc,Multiset.sum_map_mul_left]

lemma compress_eq (s t : Trunk.Side) : incidenceSum y z a s t = compressed y z a s t := by
  have e (s t : Trunk.Side) : rowWeight z (childW y a s t) s =
      totalW y a s t * rowWeight z (phi y a) s - centreW y a s t * rowWeight z (gap y a) s := by
    unfold childW
    rw [row_weight_sub,row_weight_scale,row_weight_scale]
  rw [incidenceSum,e,e,totalW_swap y a t s,compressed,residualSum,residualSum]
  ring

lemma incidence_slope (h : RegularShares y a) (s t : Trunk.Side) :
    (normalJet y z a 0 1 s t).snd = y * compressed y z a s t := by
  have e : normalJet y z a 0 1 s t =
      pin y * (sideJet y z a 0 1 s 0 * sideJet y z a 0 1 t 0 +
      pin a * (sideJet y z a 0 1 s 2 * sideJet y z a 0 1 t 0 +
        sideJet y z a 0 1 s 0 * sideJet y z a 0 1 t 2 -
        sideJet y z a 0 1 s 2 * sideJet y z a 0 1 t 2)) := by
    simp [normalJet,State.joined,State.vertex,State.transfer,Fin.sum_univ_three]
    ring
  rw [e,off_side y z a h s,off_side y z a h t,on_side y z a h s,on_side y z a h t]
  simp only [DualNumber.snd_mul,TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_add,
    TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_sub,TrivSqZeroExt.fst_sub,pin_fst,
    pin_snd,increment_fst,increment_snd,compressed,totalW,centreW]
  ring

variable {s t u v : Trunk.Side}

structure Aligned (s t u v : Trunk.Side) : Prop where
  left : BarePair s t
  right : BarePair u v
  headA : degree s = degree u
  headB : degree t = degree v
  sizesA : widths s = widths u
  sizesB : widths t = widths v

theorem first_variation (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (hy : y ≠ 0) (hy' : y ≠ 1) (h : y+a=z*(1+a)) (reg : RegularShares y a) :
    incidenceSum y z a s t = incidenceSum y z a u v := by
  have k := congrArg TrivSqZeroExt.snd
    (marks_equal y z a m e.left e.right e.headA e.headB e.sizesA e.sizesB hy hy' h)
  rw [incidence_slope y z a reg,incidence_slope y z a reg] at k
  rw [compress_eq,compress_eq]
  exact mul_left_cancel₀ hy k

lemma weights_align (e : Aligned s t u v) :
    totalW y a s t = totalW y a u v ∧ centreW y a s t = centreW y a u v ∧
    centreW y a t s = centreW y a v u := by
  simp [totalW,centreW,plain,chosen,e.headA,e.headB,e.sizesA,e.sizesB]

theorem residual_eq_of_total (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (hy : y ≠ 0) (hy' : y ≠ 1) (h : y+a=z*(1+a)) (reg : RegularShares y a)
    (centres : centreSum y z s + centreSum y z t = centreSum y z u + centreSum y z v)
    (rows : ∀ f : ℕ → K, rowWeight z f s + rowWeight z f t = rowWeight z f u + rowWeight z f v)
    (ne : centreW y a s t ≠ centreW y a t s) :
    residualSum y z a s = residualSum y z a u ∧ residualSum y z a t = residualSum y z a v := by
  have k := first_variation y z a m e hy hy' h reg
  obtain ⟨d,b,c⟩ := weights_align y a e
  rw [compress_eq,compress_eq,compressed,compressed,← d,← b,← c,← rows] at k
  have sum : residualSum y z a s + residualSum y z a t =
      residualSum y z a u + residualSum y z a v := by
    unfold residualSum
    linear_combination centres - rows (gap y a)
  have l : residualSum y z a s = residualSum y z a u := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination k - centreW y a t s * sum
  rw [l] at sum
  exact ⟨l,add_left_cancel sum⟩

end D7.Zero
