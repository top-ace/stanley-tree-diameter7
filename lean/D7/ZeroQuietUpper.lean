import D7.StateSizeThreshold
import D7.QuietOne

/-!
# A silent side with a larger minimum width

Below its minimum the factor on the side with direct terminals is a
known nonzero scalar times a power of the marker. Cancel only the
scalar. The retained power introduces no negative marker roots, and
the known subtraction on the bare side can be restored even at that
side's minimum width.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State
open D7.RowRec (group)

variable {s t u v : Trunk.Side} {p q n : ℕ} {l : ℚ}

lemma quiet_above (h : widths s=widths u) : above n s ↔ above n u := by
  have k (w : Trunk.Side) : above n w ↔ ∀ i ∈ widths w, n ≤ i := by
    constructor
    · intro a i hi
      obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hi
      exact a c hc
    exact fun a c hc => a _ (Multiset.mem_map.mpr ⟨c,hc,rfl⟩)
  rw [k,k,h]

lemma quiet_count (h : widths s=widths u) : (zeroRows s).card=(zeroRows u).card := by
  simpa only [zero_widths] using congrArg Multiset.card h

lemma quiet_visible (m : Singular s t u v) (ns : widths s=widths u) (n : ℕ) (l w : ℚ) :
    visibleL n l w s=visibleL n l w u := by
  obtain ⟨a,b⟩ := bare_parts m.es
  obtain ⟨c,d⟩ := bare_parts m.eu
  have k : tall n s ↔ tall n u := by rw [tall,tall,b,d,quiet_above ns]
  rw [visibleL,visibleL,a,c,quiet_count ns]
  by_cases h : tall n s
  · rw [ite_eq_left h,ite_eq_left (k.mp h)]
  rw [ite_eq_right h,ite_eq_right (mt k.mpr h)]

lemma quiet_scalar (h : positive t=0) (g : above (n+1) t) (l w : ℚ) :
    visibleR n l w t-visibleL n l w t =
      (residue l (direct t)-l^(direct t).card)*w^(zeroRows t).card := by
  rw [visible_full g,visibleL,ite_eq_left (show tall n t from ⟨h,g.weaken⟩),
    brightLoss,unpadded,h,Multiset.map_zero,Multiset.map_zero,Multiset.prod_zero,
    mul_one,sub_mul]

lemma quiet_return (m : Singular s t u v) (h : positive t=0) (d : direct t=direct v)
    (ns : widths s=widths u) (nt : widths t=widths v)
    (g : above (n+1) t) (f : direct t≠0) (hn : 0<n) (ht : rich l t) (w : ℚ) :
    visibleR n l w s*w^(zeroRows t).card=visibleR n l w u*w^(zeroRows t).card := by
  have k := m.width_value n l w hn ht.1
  rw [quiet_scalar h g,quiet_scalar (m.quiet h) ((quiet_above nt).mp g),
    ←d,←quiet_count nt,←quiet_visible m ns] at k
  apply mul_left_cancel₀ (sub_ne_zero.mpr (ht.direct f).2.ne)
  linear_combination k

lemma quiet_below (m : Singular s t u v) (h : positive t=0) (d : direct t=direct v)
    (ns : widths s=widths u) (nt : widths t=widths v)
    (g : above (n+1) t) (f : direct t≠0) (hn : 0<n) :
    group (zeroRows s+zeroRows t) n=group (zeroRows u+zeroRows v) n := by
  obtain ⟨l,hs,ht,hu,hv,k⟩ := sampling s t u v
  have e := ((reads_selected n hs).mul (reads_selected n ht)).equal
    ((reads_selected n hu).mul (reads_selected n hv)) (fun w => by
      rw [visible_full g,visible_full ((quiet_above nt).mp g),←quiet_count nt]
      have z : brightLoss l t=brightLoss l v := by
        rw [brightLoss,brightLoss,unpadded,unpadded,h,m.quiet h,d]
      rw [←z,mul_left_comm,mul_left_comm (visibleR n l w u),quiet_return m h d ns nt g f hn ht w])
  rw [←payload_add,←payload_add] at e
  exact sample_rows k e

lemma quiet_past (m : Singular s t u v) (ns : widths s=widths u) (nt : widths t=widths v)
    (hs : ¬above n s) (ht : ¬above n t) (hn : 0<n) :
    group (zeroRows s+zeroRows t) n=group (zeroRows u+zeroRows v) n :=
  m.regular_width hn (fun h => hs h.2) (fun h => ht h.2)
    (fun h => hs ((quiet_above ns).mpr h.2)) (fun h => ht ((quiet_above nt).mpr h.2))

theorem quiet_upper (m : Singular s t u v) (h : positive t=0) (d : direct t=direct v)
    (ns : widths s=widths u) (nt : widths t=widths v)
    (a : above q s) (l : ¬above (q+1) s) (b : above (q+1) t) (f : direct t≠0)
    (r : ¬above (p+1) t) (g : above p t) : allChildren s t=allChildren u v := by
  obtain ⟨c,hc,ec⟩ := reaches a l
  obtain ⟨i,hi,ei⟩ := reaches g r
  have hq := b i hi
  apply Quiet.single m d (h.trans (m.quiet h).symm) p
  intro n hn ne
  rcases lt_or_gt_of_ne ne with k|k
  · exact quiet_below m h d ns nt (fun j hj => k.trans_le (g j hj)) f hn
  exact quiet_past m ns nt (fun e => by have := e c hc;omega)
    (fun e => by have := e i hi;omega) hn

end D7.Zero
