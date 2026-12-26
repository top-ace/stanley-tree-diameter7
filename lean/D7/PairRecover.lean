import D7.PairUnequal

/-! # Positive recovery for two isolated zero centres -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Deck Pole

variable {s t u v : Side} {j k : ℕ}

lemma Common.empty_last (q : Common s t u v) (h : Isolated s)
    (g : Good (all s t) (all u v)) (d : First (j+1) (all s t) (all u v))
    (e : First j (bright s) (bright u)) (a : Good (bright s) (bright u))
    (b : coeffFree (j+1) s t u v*C (y 1)=impact j s u*impact 0 s v) :
    (bright s).card=(bright v).card := by
  have hj : 0<j := by
    by_contra! n
    exact e.2 (a.low _ (by omega))
  rw [empty_shift h hj,impact_zero h q.right',form_eq,form_eq,buds_card,buds_card,
    show ∀ (x y u v : Poly), x+y-(u+v)=x+(y-v)-u by intros;ring,←map_sub] at b
  exact (unequal_empty (slice_layer (allowed s) j) (slice_layer (allowed u) j) hj e.2
    (free_line d.1 (by omega) g) (norm_line (allowed s) (allowed u) a hj (by decide))
    ((display_linear _).sub (display_linear _)) b).symm

theorem Common.empty (q : Common s t u v) (m : Match s t u v) (h : Isolated s)
    (g : Good (all s t) (all u v)) (e : slice 0 (bright s)=slice 0 (bright u))
    (a : (bright s).card≠(bright v).card → Good (bright s) (bright u)) :
    all s t=all u v := by
  by_cases same : (bright s).card=(bright v).card
  · exact q.equal_empty m h g e same
  by_contra ne
  obtain ⟨k,d⟩ := first_exists ne
  obtain ⟨j,ej⟩ := test_exists k s u
  obtain ⟨l,el⟩ := test_exists k s v
  obtain ⟨z,b⟩ := q.collision m h g d ej el
  have f := ej.first (by omega)
  have hj : 0<j := by
    by_contra! n
    exact f.2 ((a same).low _ (by omega))
  by_cases r : l=0
  · subst l
    rw [Nat.add_zero] at z
    subst k
    exact same (q.empty_last h g d f (a same) b)
  exact collision_large g d z b (impact_small h _ hj) (impact_small h _ (Nat.pos_of_ne_zero r))

theorem empty_children (m : Match s t u v) (p : Seat.Fixed s u) (r : Seat.Fixed t v)
    (hs : Isolated s) (ht : Isolated t) (g : Good (all s t) (all u v))
    (es : Zero.neighbours s=Zero.neighbours u) (et : Zero.neighbours t=Zero.neighbours v)
    (side : (bright s).card≠(bright t).card → Good (bright s) (bright u)) :
    allChildren s t=allChildren u v := by
  have w : Seat.Fixed s t := ⟨hs.1.trans ht.1.symm,hs.2.trans ht.2.symm⟩
  have q : Common s t u v := ⟨w,p,⟨w.1.trans r.1,w.2.trans r.2⟩⟩
  rw [←bright_types,←bright_types] at es et
  apply child_eq p r
  apply q.empty m hs g (types_zero es)
  intro n
  have d := congrArg Multiset.card et
  rw [Multiset.card_map,Multiset.card_map] at d
  exact side (fun e => n (e.trans d))

end D7.Seat
