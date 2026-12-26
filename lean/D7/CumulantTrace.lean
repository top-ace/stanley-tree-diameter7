import D7.CumulantParts

/-! # Reading the extreme partitions by additive probes -/
noncomputable section
namespace D7.Pole
open Trunk

variable {h : ℕ} {K : Row → Laurent} {A B L : Row} {q : Laurent →+ ℚ}

lemma cons_positive (a : valid A) (ha : A≠0) (b : valid B) : valid (A.sum ::ₘ B) := by
  intro i hi
  rcases Multiset.mem_cons.mp hi with rfl|hb
  · exact valid_sum a ha
  exact b i hb

lemma Blind.short (u : Blind h (A+B) q) (a : valid A) (ha : A≠0)
    (b : valid B) (hb : 1<B.card) : pref h A q (block h B)=0 := by
  rw [block,pref_apply]
  apply u
  · apply cons_positive a ha
    intro i hi
    rw [Multiset.mem_singleton.mp hi]
    exact valid_sum b (Multiset.card_pos.mp (by omega))
  · simp
  · simp
  have := Multiset.card_pos.mpr ha
  rw [Multiset.card_add]
  simp only [Multiset.card_cons,Multiset.card_singleton]
  omega

lemma Blind.wide (u : Blind h (A+B) q) (a : valid A) (ha : 1<A.card)
    (b : valid B) (hb : 0<B.card) : pref h A q (single h B)=0 := by
  rw [single,pref_apply]
  apply u _ (cons_positive a (Multiset.card_pos.mp (by omega)) b)
  · simp
  · rw [Multiset.card_cons];omega
  rw [Multiset.card_cons,Multiset.card_add]
  omega

lemma just_one (one : A.card=1) : pref h A q (single h B)=q (single h (A+B)) := by
  rw [single,pref_apply]
  obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp one
  rw [Multiset.singleton_add,Multiset.sum_singleton,single]

def Exposed (h : ℕ) (K : Row → Laurent) (L : Row) :=
  ∀ q : Laurent →+ ℚ, Blind h L q →
    q (K L)=sign L.card*q (single h L)+
      if 1<L.card then L.card*q (block h L) else 0

lemma prefix_trace (u : Blind h (A+B) q) (a : valid A) (ha : A≠0)
    (b : valid B) (e : Exposed h K B) :
    q (block h A*K B)=if A.card=1 then sign ((A+B).card-1)*q (single h (A+B)) else 0 := by
  have x := e _ (u.next a ha)
  have s : (if 1<B.card then (B.card:ℚ)*pref h A q (block h B) else 0)=0 := by
    split
    next hb => rw [u.short a ha b hb,mul_zero]
    rfl
  rw [s,add_zero] at x
  change pref h A q (K B)=_
  rw [x]
  by_cases one : A.card=1
  · rw [ite_eq_left one,just_one one,Multiset.card_add,one,Nat.add_sub_cancel_left]
  rw [ite_eq_right one]
  by_cases t : 0<B.card
  · have := Multiset.card_pos.mpr ha
    rw [u.wide a (by omega) b t,mul_zero]
  rw [show B.card=0 by omega,sign,zero_mul]

theorem Kernel.exposed (k : Kernel h K) (L : Row) (v : valid L) : Exposed h K L := by
  induction L using Multiset.strongInductionOn with
  | _ L ih =>
    intro q u
    by_cases z : L=0
    · subst L
      simp [k.empty,sign]
    have hpos := Multiset.card_pos.mpr z
    by_cases e : L.card=1
    · rw [k.one e,e,sign,one_mul,ite_eq_right (by decide),add_zero]
    have big : 2≤L.card := by omega
    have g (p : Row × Row) (hp : p∈only L) :
        q (block h p.1*K p.2)=
        if p.1.card=1 then sign (L.card-1)*q (single h L) else 0 := by
      obtain ⟨hp,ne⟩ := Multiset.mem_filter.mp hp
      have he := Multiset.mem_antidiagonal.mp hp
      obtain ⟨a,b⟩ := valid_parts v he
      have lt : p.2<L := by
        rw [←he]
        exact lt_add_of_pos_left _ (bot_lt_iff_ne_bot.mpr ne)
      have ex := ih p.2 lt b
      rw [←he] at u ⊢
      exact prefix_trace u a ne b ex
    rw [k.rest,map_sub,map_nsmul,nsmul_eq_mul,map_multiset_sum,Multiset.map_map]
    simp only [Function.comp_def]
    rw [restricted_sum L _ _ g,sign_eq big,ite_eq_left (by omega)]
    ring

lemma Kernel.read (k : Kernel h K) (v : valid L) (len : 2≤L.card) (u : Blind h L q) :
    q (K L)=sign L.card*q (single h L)+L.card*q (block h L) := by
  rw [k.exposed L v q u,ite_eq_left (by omega)]

end D7.Pole
