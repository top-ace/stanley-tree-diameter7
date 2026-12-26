import D7.RowRecSecond
import D7.ProfileCases

/-!
# The unique moving size and its two independent flags

The combined entry at the distinguished size may cancel. The separate
activity flag on the larger side is retained even when this happens.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

def movingSide (A U : Side) (h : ℕ) := moving (profile A) (differences A U h)

structure Narrow (A B U V : Side) (h p : ℕ) : Prop where
  data : DifferentData A B U V
  order : ChangeOrder A B U V h
  weak : Weak (A+B) (U+V)
  range : h=2 ∨ h=3 ∨ h=4
  second : h=2 → A.card≤5
  higher : h=3 ∨ h=4 → A.card≤2*h-1
  single : movingSide A U h={p}
  rank : rho (differences A U h) (differences B V h)=1
  small : ∀ q, q≠p → (profile A).count q<h

variable {A B U V : Side} {h p : ℕ}

theorem DifferentData.narrow (e : DifferentData A B U V) (o : ChangeOrder A B U V h)
    (data : Weak (A+B) (U+V)) : ∃ p, Narrow A B U V h p := by
  have lower := o.lower
  have upper := e.exclude_high o data
  have w := e.family o
  rcases (show h=2 ∨ h=3 ∨ h=4 by omega) with rfl|high
  · obtain ⟨lim,⟨q,hq,count⟩,one⟩ := e.order_two o data
    refine ⟨q,e,o,data,Or.inl rfl,fun _ => lim,by omega,hq,one,?_⟩
    intro r ne
    have cost := pair_count_upper (profile A) ne
    rw [profile_card] at cost
    omega
  · obtain ⟨lim,⟨q,hq⟩,one⟩ := e.orders_three_four o data high
    refine ⟨q,e,o,data,Or.inr high,by omega,fun _ => lim,hq,one,?_⟩
    intro r ne
    have hq' : q∈moving (profile A) (differences A U h) := by rw [hq]; simp
    have price := moving_cost (fun z => (w.valid z).left) hq'
    have cost := pair_count_upper (profile A) ne
    rw [profile_card] at cost
    omega

lemma Narrow.onLeft (e : Narrow A B U V h p) : p∈movingSide A U h := by
  rw [e.single]; simp

lemma Narrow.cost (e : Narrow A B U V h p) : h≤(profile A).count p :=
  moving_cost (fun z => (e.data.relation e.order z).left) e.onLeft

lemma Narrow.first_zero (e : Narrow A B U V h p) {q : ℕ} (ne : q≠p) (z : Vector) :
    differences A U h z q=0 :=
  (e.data.relation e.order z).left q (e.small q ne)

lemma Narrow.outside (e : Narrow A B U V h p) {q : ℕ} (ne : q≠p) :
    q∈totalSizes A B U V h ↔ q∈movingSide B V h := by
  constructor
  · intro hm
    exact ((e.data.family e.order).moving_cases hm).resolve_left (by
      change q∉movingSide A U h
      rw [e.single,Finset.mem_singleton]
      exact ne)
  · intro hm
    obtain ⟨h₁,z,hz⟩ := moving_mem.mp hm
    exact moving_mem.mpr ⟨Multiset.mem_add.mpr (Or.inr h₁),z,
      by rw [Pi.add_apply,Pi.add_apply,e.first_zero ne z,zero_add]; exact hz⟩

lemma Narrow.cancellation (e : Narrow A B U V h p)
    (off : p∉totalSizes A B U V h) : p∈movingSide B V h := by
  obtain ⟨ha,z,hz⟩ := moving_mem.mp e.onLeft
  have hn : differences B V h z p≠0 := by
    intro h₀
    exact off (moving_mem.mpr ⟨Multiset.mem_add.mpr (Or.inl ha),z,
      by rw [Pi.add_apply,Pi.add_apply,h₀,add_zero]; exact hz⟩)
  have ge : h≤(profile B).count p :=
    le_of_not_gt (fun lt => hn ((e.data.relation e.order z).right p lt))
  exact moving_mem.mpr ⟨Multiset.count_pos.mp ((e.data.sizes e.order).pos.trans_le ge),z,hn⟩

def remaining (B V : Side) (h p : ℕ) := (movingSide B V h).erase p

lemma Narrow.same_remaining (e : Narrow A B U V h p) :
    remaining B V h p=(totalSizes A B U V h).erase p := by
  ext q
  rw [remaining,Finset.mem_erase,Finset.mem_erase]
  by_cases ne : q=p
  · simp [ne]
  · rw [e.outside ne]

lemma Narrow.min_size (e : Narrow A B U V h p) {q : ℕ} (hq : q∈remaining B V h p) :
    minimumRows h≤(profile B).count q := by
  obtain ⟨ne,hq'⟩ := Finset.mem_erase.mp hq
  have known := short_group e.data.left e.order.lowA (e.small q ne)
  exact isolated_minimum e.order.lower e.data.positiveB e.data.right e.order.lowB
    e.weak.flip known hq'

def mark (S : Finset ℕ) (p : ℕ) : ℕ := if p∈S then 1 else 0

lemma mark_mem {S : Finset ℕ} : mark S p=1 ↔ p∈S := by simp [mark]
lemma mark_zero {S : Finset ℕ} : mark S p=0 ↔ p∉S := by simp [mark]
lemma mark_bound (S : Finset ℕ) (p : ℕ) : mark S p≤1 := by unfold mark; split <;> decide

lemma card_mark (S : Finset ℕ) (p : ℕ) : (S.erase p).card+mark S p=S.card := by
  by_cases hp : p∈S
  · rw [mark_mem.mpr hp,Finset.card_erase_add_one hp]
  · rw [mark_zero.mpr hp,Finset.erase_eq_of_notMem hp,add_zero]

end D7.RowRec
