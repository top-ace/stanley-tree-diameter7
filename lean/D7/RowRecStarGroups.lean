import D7.RowRecStarLimit

/-! # All terminal aggregates on the zero star -/

noncomputable section
namespace D7.RowRec
open Trunk (widths zeroRows degree direct)
open D7.Zero (LabelField JointField formalZ varY constY labelZ rowWeight bucket phi psi plain
  chosen labelSum typeValue)

variable {K : Type} [Field K] (y z a : K) {s t u v : Trunk.Side}

lemma grouped_star (s t : Trunk.Side) :
    rawStar y z a s t = rowWeight z (spokeTest y a s) s +
      (a*chosen y s)*typeValue y z (markedHeads s t) := by
  have add : rowWeight z (spokeTest y a s) s =
      rowWeight z (fun p => plain y a s*phi y a p) s +
        rowWeight z (fun p => (a*chosen y s)*psi y p) s := by
    simp only [rowWeight,spokeTest,add_mul,Multiset.sum_map_add]
  rw [rawStar,starLoad,add,D7.Zero.row_weight_scale,D7.Zero.row_weight_scale]
  ring

lemma StarData.marked_eq (e : StarData s t u v) (hs : (zeroRows s).sum=(zeroRows u).sum) :
    markedHeads s t=markedHeads u v := by
  have h := e.upper_heads
  rw [upperHeads,upperHeads,hs] at h
  exact add_right_cancel h

lemma StarData.equal_test (e : StarData s t u v) (hs : (zeroRows s).sum=(zeroRows u).sum)
    (hy : y≠0) (hy' : y≠1) (rule : y+a=z*(1+a)) (reg : D7.Zero.RegularShares y a) :
    rowWeight z (spokeTest y a s) s=rowWeight z (spokeTest y a s) u := by
  have k := e.raw_star y z a hy hy' rule reg
  have b : plain y a s=plain y a u := by rw [plain,plain,e.spokes]
  have c : chosen y s=chosen y u := by rw [chosen,chosen,e.radius,e.spokes]
  have w : spokeTest y a s=spokeTest y a u := by
    funext p;rw [spokeTest,spokeTest,b,c]
  rw [grouped_star,grouped_star,e.marked_eq hs,c,←w] at k
  exact add_right_cancel k

theorem StarData.spoke_groups (e : StarData s t u v) (h : 2≤(zeroRows s).card) (p : ℕ) :
    bucket s p=bucket u p := by
  by_cases m : p ∈ widths s
  · let S := (widths s).toFinset
    have pos : ∀ q ∈ S, 0<q := fun _ hm => Trunk.widths_positive s _ (Multiset.mem_toFinset.mp hm)
    let f := fun j => form curve (bucket s j)-form curve (bucket u j)
    apply curve_injective
    apply sub_eq_zero.mp
    have hd : 0<degree s := Trunk.centre_positive e.trees.left
    apply independent_limit (last_multiplier s hd) pos (spokeTest labelZ lastTilt s)
      (fun _ hj => last_spoke s (pos _ hj)) f _ p (Multiset.mem_toFinset.mpr m)
    have un : labelZ≠1 := by
      intro r
      have w : AtValue 0 labelZ formalZ := at_literal _ _
      rw [r] at w
      exact D7.Zero.formalZ_ne (w.unique (at_one _))
    have hw : ∀ q ∈ widths s, q∈S := fun _ hm => Multiset.mem_toFinset.mpr hm
    have hv : ∀ q ∈ widths u, q∈S := by rw [←e.spokes];exact hw
    have k := e.equal_test labelZ (varY LabelField)⁻¹ lastTilt (e.spoke_total h)
      (constY_ne (D7.Zero.varY_ne _)) un last_rule last_regular
    rw [D7.Zero.bucket_sum _ s S _ hw,D7.Zero.bucket_sum _ u S _ hv] at k
    simp only [f,map_sub,reLabel_row,mul_sub,Finset.sum_sub_distrib,k,sub_self]
  rw [D7.Zero.bucket_empty m,D7.Zero.bucket_empty (show p ∉ widths u from e.spokes ▸ m)]

end D7.RowRec
