import D7.ZeroMarkSide

/-!
# Marked evaluation from an oriented pair of weighted zero sides

The ordinary perturbation at zero marks is fixed by the two centre
weights and their zero-child weight multisets. It can therefore be
subtracted. The remaining marked evaluation has x = 0 and arbitrary
neighbour marks supplied by the actual side data.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk DualNumber

variable {K : Type} [Field K] (y z a δ : K)

lemma inc_expansion (v : K) :
    Expansion δ (increment (δ*v)) (increment (0*v)) (increment (1*v)) := by
  simpa using shift_expansion δ v

lemma transfer_expansion {A B C : State.Vector3 (DualNumber K)}
    (e : ∀ i, Expansion δ (A i) (B i) (C i)) (i : Fin 3) :
    Expansion δ
      (State.transfer eps eps (pin y) ((1+eps)*pin a) A i)
      (State.transfer eps eps (pin y) ((1+eps)*pin a) B i)
      (State.transfer 0 0 (pin y) ((1+0)*pin a) C i) := by
  have x := eps_expansion δ
  have p := fixed_expansion δ y
  have g := ((one_expansion δ).add x).mul (fixed_expansion δ a)
  rcases State.states i with rfl|rfl|rfl
  · exact ((e 0).add (x.mul (e 1))).add (g.mul (e 2))
  · exact ((p.mul (e 0)).add ((x.mul p).mul (e 1))).add (g.mul (e 2))
  exact ((p.mul (e 0)).add (x.mul (e 1))).sub ((p.add x).mul (e 2))

lemma child_expansion (p : ℕ) (v : K) (i : Fin 3) :
    Expansion δ (childJet y a eps p (increment (δ*v)) i)
      (childJet y a eps p (increment (0*v)) i) (childJet y a 0 p (increment (1*v)) i) := by
  apply transfer_expansion
  intro j
  rcases State.states j with rfl|rfl|rfl
  · exact one_expansion δ
  · exact fixed_expansion δ _
  exact (fixed_expansion δ (y^p)).mul (inc_expansion δ v)

lemma side_expansion (s : Trunk.Side) (i : Fin 3) :
    Expansion δ (sideJet y z a eps δ s i) (sideJet y z a eps 0 s i)
      (sideJet y z a 0 1 s i) := by
  rw [sideJet,sideJet,sideJet]
  apply Expansion.mul
  · have p := (fixed_expansion δ y).pow (posStars s).card
    rcases State.states i with rfl|rfl|rfl
    · exact one_expansion δ
    · exact p
    exact p.mul (inc_expansion δ _)
  apply Expansion.prod
  intro c
  exact child_expansion y a δ c.card (labelSum z c) i

lemma total_expansion (s t : Trunk.Side) :
    Expansion δ (normalJet y z a eps δ s t) (normalJet y z a eps 0 s t)
      (normalJet y z a 0 1 s t) := by
  have k (i : Fin 3) : Expansion δ
      (State.vertex eps (pin y) ((1+eps)*pin a) i)
      (State.vertex eps (pin y) ((1+eps)*pin a) i)
      (State.vertex 0 (pin y) ((1+0)*pin a) i) := by
    rcases State.states i with rfl|rfl|rfl
    · exact fixed_expansion δ y
    · exact eps_expansion δ
    exact ((one_expansion δ).add (eps_expansion δ)).mul (fixed_expansion δ a)
  simp only [normalJet,State.joined,Fin.sum_univ_three]
  apply Expansion.add
  · apply Expansion.add
    · exact (k 0).mul ((side_expansion y z a δ s 0).mul
        (transfer_expansion y a δ (side_expansion y z a δ t) 0))
    · exact (k 1).mul ((side_expansion y z a δ s 1).mul
        (transfer_expansion y a δ (side_expansion y z a δ t) 1))
  exact (k 2).mul ((side_expansion y z a δ s 2).mul
      (transfer_expansion y a δ (side_expansion y z a δ t) 2))

lemma unmarked_side {s u : Trunk.Side} (hd : degree s = degree u) (hm : widths s = widths u) :
    sideJet y z a eps 0 s = sideJet y z a eps 0 u := by
  have h : (posStars s).card = (posStars u).card := by
    rw [active_count, active_count, hm] at hd
    exact add_right_cancel hd
  have e (t : Trunk.Side) (i : Fin 3) :
      ((zeroRows t).map fun c => childJet y a eps c.card (increment (0*labelSum z c)) i).prod =
      ((widths t).map fun p => childJet y a eps p 1 i).prod := by simp [widths]
  funext i
  rw [sideJet,sideJet,e,e,hm,h]
  simp

lemma delta_ne (h : y ≠ 1) : delta y ≠ 0 := by
  rw [delta,sub_ne_zero]
  exact fun e => h (inv_eq_one.mp e)

theorem marks_equal {s t u v : Trunk.Side} (m : Trunk.Match s t u v)
    (hs : BarePair s t) (hu : BarePair u v)
    (hd : degree s = degree u) (he : degree t = degree v)
    (hm : widths s = widths u) (hn : widths t = widths v)
    (hy : y ≠ 0) (hy' : y ≠ 1) (h : y+a = z*(1+a)) :
    normalJet y z a 0 1 s t = normalJet y z a 0 1 u v := by
  have hb : normalJet y z a eps 0 s t = normalJet y z a eps 0 u v := by
    rw [normalJet,normalJet,unmarked_side y z a hd hm,unmarked_side y z a he hn]
  exact read_mark (total_expansion y z a (delta y) s t) (total_expansion y z a (delta y) u v)
    (delta_ne y hy') (normal_jet_eq y z a m hs hu hy h) hb

end D7.Zero
