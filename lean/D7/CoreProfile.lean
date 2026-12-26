import D7.CoreCompare

/-!
# Unified leading and next coefficients

A zero centre contributes one extra factor of X to both readings.
This convention avoids negative degrees at one zero child.
-/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Deck Pole

structure Profile where
  den : ℕ
  num : ℕ
  label : ℕ
  factor : Poly
  mass : Laurent
  result : Laurent

def station (x : Profile) (s : Side) := x.factor*G s
def rest (x : Profile) (s : Side) (A B : Bag) :=
  x.factor*((x.den:Poly)*act s A B-(x.num:Poly)*G s*normShift x.label A B)
def offset (x : Profile) (A B : Bag) := (x.num:Poly)*normShift x.label A B

structure Fits (j : ℕ) (s : Side) (A B : Bag) (x : Profile) : Prop where
  pos : 0<x.label
  nz : x.mass≠0
  top : Head (station x s) (zeroRows s).card x.mass
  low : Head (rest x s A B) ((zeroRows s).card+j) x.result

def bareProfile (u : Stats) (A B : Bag) : Profile :=
  ⟨u.A,u.sum,1,X,u.A*y 1,u.linear*responseAt A B 1+u.beta • responseAt A B 2⟩

def litProfile (i : ℕ) (u : Stats) (A B : Bag) : Profile :=
  ⟨1,1,i,1,u.P,u.A*(b i*(responseAt A B (i+1)-z i*responseAt A B i))⟩

variable {s : Side} {j : ℕ} {A B : Bag} {u : Stats}

lemma bare_fits (m : Moment j A B) (d : Data (zeroRows s) u)
    (a : leaves s=0) (ne : zeroRows s≠0) : Fits j s A B (bareProfile u A B) := by
  let _ := Pole.char0
  refine ⟨Nat.one_pos,mul_ne_zero (Nat.cast_ne_zero.mpr (d.a_pos (positive s) ne).ne') (y_ne _),?_,?_⟩
  · rw [station,bare_G a];exact d.bare
  have e := m.bare d
  rw [bare_rest a] at e
  exact e

lemma lit_fits (m : Moment j A B) (d : Data (zeroRows s) u)
    (a : leaves s≠0) : Fits j s A B (litProfile (leaves s) u A B) := by
  let _ := Pole.char0
  refine ⟨Nat.pos_of_ne_zero a,Nat.cast_ne_zero.mpr (d.p_pos (positive s)).ne',?_,?_⟩
  · simp only [station,litProfile,one_mul,d.prod]
    exact lit_head a
  have e := m.lit d (Nat.pos_of_ne_zero a)
  rw [lit_rest a] at e
  simpa only [rest,litProfile,Nat.cast_one,one_mul] using e

end D7.Seat
