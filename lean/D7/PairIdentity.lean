import D7.RecoveredChildren

/-!
# A quadratic comparison without exponential or logarithmic series

For normalized open sides P, Q, U, V the exact relation
P (P + Q − U − V) = PQ − UV + (P − U)(P − V)
controls both the total and allocation terms, including order zero.
-/
noncomputable section
open PowerSeries
namespace D7.Seat
open Trunk Deck Machine Symbol Ordered

def joined (s : Side) := bound model (bright s)
def together (s t : Side) := joined s*joined t
def compare (s t u v : Side) := joined s+joined t-joined u-joined v
def splitChange (s u v : Side) := (joined s-joined u)*(joined s-joined v)
def splitImpact (s u v : Side) := (shutSide s-shutSide u)*(shutSide s-shutSide v)

variable {s t u v : Side} {j k n : ℕ} {a c : Dual}

lemma together_eq (s t : Side) : together s t=bound model (all s t) := by
  simp [together,joined,bound,FD.openPool,FD.pool,all]

lemma together_at (d : Below k (all s t) (all u v)) :
    At (k+1) (together s t-together u v)
      (FD.delta (slice k (all s t)) (slice k (all u v)) (marked model)) := by
  let _ := Pole.char0
  rw [together_eq,together_eq]
  exact ⟨(bound_first model d).1,(bound_first model d).2⟩

lemma joined_at (d : Below j (bright s) (bright u)) :
    At (j+1) (joined s-joined u) (change j s u) := by
  let _ := Pole.char0
  exact ⟨(bound_first model d).1,(bound_first model d).2⟩

lemma compare_eq (s t u v : Side) :
    joined s*compare s t u v=together s t-together u v+splitChange s u v := by
  rw [compare,together,together,splitChange]
  ring

lemma compare_at (d : At n (together s t-together u v) c) (m : At n (splitChange s u v) a) :
    At n (compare s t u v) (c+a) := by
  have x := d.add m
  rw [←compare_eq] at x
  have e : constantCoeff (joined s)=1 := bound_unit _ _
  have z := FD.inv_mul e
  have u := congrArg constantCoeff z
  rw [map_mul,e,mul_one,map_one] at u
  have y := x.left (FD.inv1 (joined s))
  rwa [←mul_assoc,z,one_mul,u,one_mul] at y

structure Common (s t u v : Side) : Prop where
  right : Fixed s t
  left' : Fixed s u
  right' : Fixed s v

lemma Common.open_sum (q : Common s t u v) :
    opening s+opening t-opening u-opening v=core model s*compare s t u v := by
  simp only [opening,half,←q.right.core,←q.left'.core,←q.right'.core,
    compare,joined,mul_add,mul_sub]

lemma Common.open_pair (q : Common s t u v) :
    opening s*opening t-opening u*opening v=
      core model s^2*(together s t-together u v) := by
  simp only [opening,half,←q.right.core,←q.left'.core,←q.right'.core,together,joined]
  ring

lemma Common.closed_sum (q : Common s t u v) (d : At n (together s t-together u v) c)
    (m : At n (splitChange s u v) a) :
    At n (shutSide s+shutSide t-shutSide u-shutSide v)
      (Hub.psi model.y (start s*(c+a))) := by
  have x := (compare_at d m).left (core model s)
  rw [←q.open_sum] at x
  simpa only [map_add,map_sub,shutSide,start] using x.shut model.u model.y

end D7.Seat
