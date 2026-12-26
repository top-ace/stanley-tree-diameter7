import D7.StateRecognize

/-!
# Positive row factors with the zero children removed

For a centre, the first coordinate is its number of direct terminals
plus its number of positive children. For a positive child this is
the size of its row. The second coordinate is its terminal multiset.
-/

noncomputable section
namespace D7.State
open D7.Trunk

def packet (s : Side) : Multiset Tag :=
  (effective s,direct s) ::ₘ ((positive s).map fun j => (j.2.card,j.2))

def packetValue (a b y : ℚ) (p : Tag) :=
  residue a p.2 - y^p.1 * residue b p.2

def packetProduct (a b y : ℚ) (e : Multiset Tag) := (e.map (packetValue a b y)).prod

def bothLit (s t : Side) := Trunk.leaves s ≠ 0 ∧ Trunk.leaves t ≠ 0

lemma packet_side (a b y : ℚ) (s : Side) :
    packetProduct a b y (packet s) = centreFactor a b y s * litScale a b y s := by
  rw [packetProduct,packet,Multiset.map_cons,Multiset.prod_cons,Multiset.map_map]
  rfl

lemma packet_add (a b y : ℚ) (e f : Multiset Tag) :
    packetProduct a b y (e+f) = packetProduct a b y e * packetProduct a b y f := by
  simp [packetProduct]

lemma packet_jet (a b y : ℚ) {s t : Side} (h : bothLit s t) :
    (deformation a b y s t).coeff (litCount s + litCount t) =
      y * (darkScale a b y s * darkScale a b y t) *
      packetProduct a b y (packet s + packet t) := by
  rw [positive_leading a b y h.1 h.2,packet_add,packet_side,packet_side,sideScale,sideScale]
  ring

lemma packet_weights {s t u w : Side} (m : Match s t u w) (h : bothLit s t) :
    widths s + widths t = widths u + widths w := by
  obtain ⟨a,b⟩ := (recognize m).mp h
  have e := m.weights
  rw [config_pool,config_pool] at e
  simpa [zside,zhead,h.1,h.2,a,b] using e

lemma terminal_card_parts (s : Side) : (terminals s).card = litCount s + (widths s).sum := by
  rw [terminals,Multiset.card_add,tip_split,Multiset.card_add,dark_size,litCount]
  have e : ((positive s).map Prod.snd).sum.card =
      ((positive s).map fun p => p.2.card).sum := by
    generalize positive s = l
    induction l using Multiset.induction_on with
    | empty => simp
    | cons p l ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_add,ih,Multiset.map_cons,
        Multiset.sum_cons]
  rw [e]
  omega

theorem lit_count_eq {s t u w : Side} (m : Match s t u w) (h : bothLit s t) :
    litCount s + litCount t = litCount u + litCount w := by
  have ht := congrArg Multiset.card m.tips
  simp only [Multiset.card_add,terminal_card_parts] at ht
  have hw := congrArg Multiset.sum (packet_weights m h)
  simp only [Multiset.sum_add] at hw
  omega

lemma darkScale_product (a b y : ℚ) (s t : Side) :
    darkScale a b y s * darkScale a b y t =
      (y*b-a)^(widths s + widths t).card * (y-1)^(widths s + widths t).sum := by
  simp only [Multiset.card_add,Multiset.sum_add,pow_add,zero_widths,darkScale,dark_total]
  ring

theorem packet_product_eq {s t u w : Side} (m : Match s t u w) (h : bothLit s t)
    (a b y : ℚ) (hy : y ≠ 0) (hy' : y ≠ 1) (hg : y*b-a ≠ 0) :
    packetProduct a b y (packet s + packet t) = packetProduct a b y (packet u + packet w) := by
  have e := packet_jet a b y h
  rw [deformation_eq a b y m,lit_count_eq m h,packet_jet a b y ((recognize m).mp h),
    darkScale_product,darkScale_product,packet_weights m h] at e
  exact mul_left_cancel₀ (mul_ne_zero hy
    (mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ (sub_ne_zero.mpr hy')))) e.symm

lemma packet_pos {s : Side} (h : 0 < effective s) : ∀ p ∈ packet s, 0 < p.1 := by
  intro p hp
  rw [packet,Multiset.mem_cons] at hp
  rcases hp with rfl|hp
  · exact h
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hp
  obtain ⟨l,hl,rfl⟩ := Multiset.mem_map.mp ha
  exact Multiset.card_pos.mpr (Multiset.mem_filter.mp (Multiset.mem_filter.mp hl).1).2

end D7.State

