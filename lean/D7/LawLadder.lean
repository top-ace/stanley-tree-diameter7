import D7.LawVectors

/-! # The step at each numerator cutoff -/
noncomputable section
open OrderDual
namespace D7.Arc
open Trunk Pole SeriesOps Cutoff Initial

def readLevel (j h d N : ℕ) (n : Mon) :=
  iterate (1+SeriesOps.y h) (fun t => useLevel N (h+t)) d (j+1) (padded j N n)
def rise (j h d N : ℕ) (n : Mon) := readLevel j h d (N+1) n-readLevel j h d N n

variable {j h d N : ℕ}

lemma read_ignore (j h d N : ℕ) : ignores (readLevel j h d N) N := by
  intro i hi n
  simp only [readLevel,padded,cap_high hi]

lemma rise_ignore (j h d N : ℕ) : ignores (rise j h d N) (N+1) := by
  intro i hi n
  rw [rise,rise,read_ignore j h d _ i hi,read_ignore j h d _ i (by omega)]

lemma padded_down (j N : ℕ) (n : Mon) :
    (padded j (N+1) n).map (min N)=(padded j N n).map (min N) := by
  rw [padded,padded,Multiset.map_map,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i _
  have u := cap_down n i.val N
  simp only [Function.comp_apply]
  omega

lemma rise_dvd (hp : 0<h) (j d N : ℕ) (n : Mon) :
    SeriesOps.y (N+1) ∣ rise j h d N n := by
  rw [rise,readLevel,readLevel,←iter_cut _ hp d _ N,←padded_down,iter_cut _ hp]
  exact iter_diff _ _ _ _ (fun i => level_div _ _)

lemma read_end {L : Row} (hd : 0<d) (v : Pole.valid L) (l : L.card=j)
    (le : h+L.sum+d≤N) : readLevel j h d N (vec L)=numerator d h L := by
  rw [readLevel,padded_eq v l (by omega),numerator,l]
  apply iter_eq _ _ _ v hd
  intro i _ hi
  rw [useLevel,ite_eq_left (by omega)]

def startValue {T : Type} [CommRing T] (j : ℕ) (u : T) :=
  iterate u (fun _ => 1) 0 (j+1) (Multiset.replicate j 1)

lemma read_base (j : ℕ) (hd : 0<d) (le : N≤h) (n : Mon) :
    readLevel j h d N n=startValue j (1+SeriesOps.y h) := by
  rw [readLevel,startValue]
  refine Eq.trans (iter_eq _ _ (fun _ => 1) (padded_positive j N n) hd
    (fun i hi _ => by rw [useLevel,ite_eq_right (by omega)])) ?_
  have e := same_constant (1+SeriesOps.y h) 0 d (j+1) (padded j N n) (fun _ => 1)
  rwa [Multiset.map_const',padded_card,eq_comm] at e

end D7.Arc
