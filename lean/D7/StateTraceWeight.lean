import D7.StateTraceLimit

/-!
# The terminal-size weighted label sum

The internal-edge term is constant in a. When the zero rows, the
effective degrees and direct terminal counts agree by side, the
difference of the zero corrections has zero first coefficient.
-/

noncomputable section
namespace D7.State
open D7.Trunk Filter Topology

structure Parallel (s u : Side) : Prop where
  rate : effective s = effective u
  size : (direct s).card = (direct u).card
  dark : zeroRows s = zeroRows u

def typeWeight (k : Kind) := weightSlope k.1*k.1*k.2
def sideWeight (s : Side) := weightSlope (effective s)*(direct s).card*Trunk.leaves s +
  ((positive s).map (typeWeight ∘ childType)).sum

variable {s t u w : Side}

lemma sum_first {ι : Type} (l : Multiset ι) (f : ι → Jet) :
    (l.map f).sum.fst = (l.map fun j => (f j).fst).sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons i l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,TrivSqZeroExt.fst_add,ih,
      Multiset.map_cons,Multiset.sum_cons]

lemma sum_second {ι : Type} (l : Multiset ι) (f : ι → Jet) :
    (l.map f).sum.snd = (l.map fun j => (f j).snd).sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons i l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,TrivSqZeroExt.snd_add,ih,
      Multiset.map_cons,Multiset.sum_cons]

lemma child_first (a : ℚ) (s : Side) :
    (childShare a s).fst = ((positive s).map fun j => share j.2.card).sum := by
  rw [childShare,sum_first]
  rfl

lemma head_first (a : ℚ) (s : Side) : (headQ a s).fst = share (effective s) := rfl
lemma head_second (a : ℚ) (s : Side) :
    (headQ a s).snd = weightSlope (effective s)*sigmaRow a (direct s) := rfl

lemma edges_constant (a : ℚ) (s t : Side) : (edgeTrace a s t).snd = (edgeTrace 0 s t).snd := by
  simp only [edgeTrace,DualNumber.snd_mul,TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.snd_sub,south_fst,north_fst,south_snd,north_snd,sub_self,zero_mul,
    TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,head_first,child_first]

lemma shade_bounded (s : Side) : ∃ v : ℚ,
    Tendsto (fun n => (shadeDelta (sampleAt n) s).fst) atTop (𝓝 v) := by
  refine ⟨((zeroRows s).map fun c => if c.card=1 then (-1:ℚ) else 0).sum,?_⟩
  simp only [shadeDelta,sum_first]
  exact tendsto_multiset_sum (f:=fun c n => (shadeDiff (sampleAt n) c).fst)
    (a:=fun c => if c.card=1 then -1 else 0) (zeroRows s)
    (fun _ h => shade_limit (zero_size h))

lemma Parallel.adjust (k : Parallel s u) :
    FirstAt (fun a => (adjustTrace a s).snd-(adjustTrace a u).snd) 0 := by
  obtain ⟨v,hv⟩ := shade_bounded u
  have e := ((first_sigma (direct s)).sub (first_sigma (direct u))).const_mul
    (weightSlope (effective u))
  rw [k.size,sub_self,mul_zero] at e
  apply (e.bounded (g:=fun a => (shadeDelta a u).fst) hv).congr
  intro a _
  simp only [adjustTrace,DualNumber.snd_mul,head_first,head_second,k.rate,shadeDelta,k.dark]
  ring

lemma weighted_child_limit (j : Tag) :
    FirstAt (fun a => (tagTrace a j).snd) (typeWeight (childType j)) := by
  apply (((first_sigma j.2).const_mul (weightSlope j.2.card)).mul_const (j.1:ℚ)).congr
  intro a _
  rw [tagTrace,DualNumber.snd_mul,TrivSqZeroExt.snd_natCast,TrivSqZeroExt.fst_natCast,
    mul_zero,zero_add,signed_snd]
  rfl

lemma weighted_label_limit (s : Side) :
    FirstAt (fun a => (labelTrace a s).snd) (sideWeight s) := by
  have h := ((first_sigma (direct s)).const_mul (weightSlope (effective s))).mul_const
    (Trunk.leaves s:ℚ)
  have k := first_at_sum (positive s) (fun j a => (tagTrace a j).snd)
    (typeWeight ∘ childType) (fun j _ => weighted_child_limit j)
  apply (h.add k).congr
  intro a _
  rw [labelTrace,TrivSqZeroExt.snd_add,DualNumber.snd_mul,
    TrivSqZeroExt.snd_natCast,TrivSqZeroExt.fst_natCast,mul_zero,zero_add,head_second,sum_second]

theorem Window.weight (m : Window s t u w) (a : Parallel s u) (b : Parallel t w) :
    sideWeight s + sideWeight t = sideWeight u + sideWeight w := by
  have h := (((weighted_label_limit s).add (weighted_label_limit t)).sub
    ((weighted_label_limit u).add (weighted_label_limit w))).add (a.adjust.add b.adjust)
  rw [add_zero,add_zero] at h
  apply sub_eq_zero.mp
  apply h.constant (k:=(edgeTrace 0 u w).snd-(edgeTrace 0 s t).snd)
  intro r hr
  have e := congrArg TrivSqZeroExt.snd (m.variation hr)
  simp only [TrivSqZeroExt.snd_add,edges_constant r] at e
  linear_combination e

end D7.State
