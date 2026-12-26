import D7.ZeroSplitWeights
import D7.RowRecGroups

/-!
# Grouped terminal rows and centre neighbours

A centre-neighbour type is the pair (number of terminals, original
leaf label), with first entry zero allowed. A zero-child aggregate
is the multiset sum of rows of the specified size, using RowRec.group.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

def neighbours (s : Trunk.Side) : Multiset Kind :=
  (s.filter fun b => label b ≠ 0).map (childType ∘ tag)

def bucket (s : Trunk.Side) (p : ℕ) := (RowRec.group (zeroRows s) p).sum

def Combined (s t u v : Trunk.Side) : Prop := ∀ p,
  (RowRec.group (zeroRows s + zeroRows t) p).sum =
    (RowRec.group (zeroRows u + zeroRows v) p).sum

def SideData (s u : Trunk.Side) : Prop :=
  neighbours s = neighbours u ∧ ∀ p, bucket s p = bucket u p

lemma bucket_add {s t u v : Trunk.Side} (h : Combined s t u v) (p : ℕ) :
    bucket s p + bucket t p = bucket u p + bucket v p := by
  simpa only [bucket,RowRec.group,Multiset.filter_add,Multiset.sum_add] using h p

lemma bucket_empty {s : Trunk.Side} {p : ℕ} (h : p ∉ widths s) : bucket s p = 0 := by
  have hg : (RowRec.group (zeroRows s) p).card = 0 := by
    rw [RowRec.group_card]
    exact Multiset.count_eq_zero.mpr h
  rw [bucket,Multiset.card_eq_zero.mp hg,Multiset.sum_zero]

lemma neighbours_parts (s : Trunk.Side) :
    neighbours s = (direct s).map tipType + (positive s).map childType := by
  have e : neighbours s =
      ((active s).map (childType ∘ tag)).filter (fun p => p.2 ≠ 0) := by
    rw [neighbours,active,Multiset.filter_map,Multiset.filter_filter]
    apply congrArg (Multiset.map (childType ∘ tag))
    apply Multiset.filter_congr
    intro b _
    change label b ≠ 0 ↔ label b ≠ 0 ∧ b ≠ 0
    exact ⟨fun h => ⟨h,by rintro rfl; exact h (by simp [label])⟩,And.left⟩
  rw [e,split_types,Multiset.filter_add]
  have left : ((direct s).map tipType).filter (fun p => p.2 ≠ 0) = (direct s).map tipType := by
    apply Multiset.filter_eq_self.mpr
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hi
    obtain ⟨hb,hr⟩ := Multiset.mem_filter.mp hb
    intro he
    exact (Multiset.mem_filter.mp hb).2 (by
      change label b = 0 at he
      rw [simple_eq hr,he,Multiset.replicate_zero])
  rw [left]
  simp only [positive,childData,Multiset.filter_map,Multiset.map_map]
  rfl

variable {F : Type} [Field F] (y z : F)

lemma label_sum_add (b c : Row) : labelSum z (b+c) = labelSum z b + labelSum z c := by
  simp [labelSum]

lemma grouped_sum (A : Multiset Row) (S : Finset ℕ) (f : ℕ → F)
    (hs : ∀ c ∈ A, c.card ∈ S) :
    (A.map (fun c => f c.card * labelSum z c)).sum =
      ∑ p ∈ S, f p * labelSum z (RowRec.group A p).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [labelSum,RowRec.group]
  | cons c A ih =>
    have hc := hs c (Multiset.mem_cons_self _ _)
    have he (p : ℕ) : labelSum z (RowRec.group (c ::ₘ A) p).sum =
        (if p=c.card then labelSum z c else 0) + labelSum z (RowRec.group A p).sum := by
      by_cases h : p=c.card <;> simp [RowRec.group,h,label_sum_add]
    rw [Multiset.map_cons,Multiset.sum_cons,ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))]
    simp only [he,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',hc,ite_true]

lemma bucket_sum (s : Trunk.Side) (S : Finset ℕ) (f : ℕ → F)
    (hs : ∀ p ∈ widths s, p ∈ S) :
    rowWeight z f s = ∑ p ∈ S, f p * labelSum z (bucket s p) :=
  grouped_sum z (zeroRows s) S f (fun c hc => hs _ (Multiset.mem_map.mpr ⟨c,hc,rfl⟩))

lemma combined_rows {s t u v : Trunk.Side} (h : Combined s t u v) (f : ℕ → F) :
    rowWeight z f s + rowWeight z f t = rowWeight z f u + rowWeight z f v := by
  let S := (widths s + widths t + widths u + widths v).toFinset
  rw [bucket_sum z s S f (by intro p hp; simp [S,hp]),bucket_sum z t S f (by intro p hp; simp [S,hp]),
    bucket_sum z u S f (by intro p hp; simp [S,hp]),bucket_sum z v S f (by intro p hp; simp [S,hp]),
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← mul_add,← mul_add,← label_sum_add,← label_sum_add,bucket_add h]

def typeValue (m : Multiset Kind) := (m.map fun p => y^p.1 * z^p.2).sum

lemma centre_value (s : Trunk.Side) : centreSum y z s = typeValue y z (neighbours s) := by
  induction s using Multiset.induction_on with
  | empty => simp [centreSum,typeValue,neighbours]
  | cons b s ih =>
    rw [centreSum,Multiset.map_cons,Multiset.sum_cons,← centreSum,ih]
    by_cases h : label b=0 <;>
      simp [typeValue,neighbours,posMark,neighbour,childType,tag,h]

lemma neighbours_total {s t u v : Trunk.Side} (h : neighbours s + neighbours t =
    neighbours u + neighbours v) :
    centreSum y z s + centreSum y z t = centreSum y z u + centreSum y z v := by
  rw [centre_value,centre_value,centre_value,centre_value]
  simpa only [typeValue,Multiset.map_add,Multiset.sum_add] using congrArg (typeValue y z) h

end D7.Zero
