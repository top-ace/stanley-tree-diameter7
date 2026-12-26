import D7.StateDarkRows

/-!
# A pole test with strict signs

Evaluate at x = -u with 0 < z < 1, 0 < u ≤ 1/2 and uy > 1.
Both contributions of a zero child are strictly negative. In
absolute value its state-1 factor is larger than the state-0
factor and at most twice as large. These uniform inequalities
will prevent a spurious zero in a centre factor.
-/

noncomputable section
namespace D7.State
open D7.Trunk

structure Test (u y z a : ℚ) : Prop where
  pos : 0 < u
  small : u ≤ 1/2
  large : 1 < y
  gap : 1 < u*y
  zpos : 0 < z
  zsmall : z < 1
  bound : u*y ≤ a

variable {u y z a : ℚ}

lemma Test.tip_pos (h : Test u y z a) (j : ℕ) : 0 < 1 + -u*z^j := by
  have hh := mul_le_of_le_one_right h.pos.le (pow_le_one₀ h.zpos.le h.zsmall.le (n:=j))
  linarith [h.small]

lemma Test.terminal_pos (h : Test u y z a) (c : Row) : 0 < terminalProd (-u) z c :=
  rational_prod_pos _ _ fun j _ => h.tip_pos j

lemma Test.terminal_bound (h : Test u y z a) (c : Row) :
    y^c.card * terminalProd (-u) z c ≤ starProd (-u) y z c := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd,starProd]
  | cons i c ih =>
    have hy := zero_lt_one.trans h.large
    have e : y * (1+ -u*z^i) ≤ y+ -u*z^i := by
      have hh := mul_nonneg (sub_nonneg.mpr h.large.le) (mul_nonneg h.pos.le (pow_nonneg h.zpos.le i))
      linarith
    have ha := mul_pos hy (h.tip_pos i)
    rw [Multiset.card_cons,pow_succ',terminalProd,Multiset.map_cons,Multiset.prod_cons,
      ←terminalProd,starProd,Multiset.map_cons,Multiset.prod_cons,←starProd,mul_mul_mul_comm]
    exact mul_le_mul e ih (mul_pos (pow_pos hy _) (h.terminal_pos _)).le (ha.le.trans e)

def absDark (u y z a k : ℚ) (c : Row) := -darkTerm (-u) (-u) y z (-a) k (-u) c

lemma absDark_eq (k : ℚ) (c : Row) :
    absDark u y z a k c =
      k*((u*y^c.card-1)*terminalProd (-u) z c) + a*starProd (-u) y z c := by
  unfold absDark darkTerm
  ring

lemma Test.child_bound (h : Test u y z a) {c : Row} (hc : 0 < c.card) :
    0 < absDark u y z a 1 c ∧ absDark u y z a 1 c < absDark u y z a y c ∧
    absDark u y z a y c ≤ 2*absDark u y z a 1 c := by
  have hy := zero_lt_one.trans h.large
  have hp := h.terminal_pos c
  have ht := h.terminal_bound c
  have hs := (mul_pos (pow_pos hy c.card) hp).trans_le ht
  have ha := h.gap.trans_le h.bound
  have he : y ≤ y^c.card := by
    simpa only [pow_one] using pow_le_pow_right₀ h.large.le (show 1 ≤ c.card from hc)
  have hb := mul_pos (sub_pos.mpr (h.gap.trans_le (mul_le_mul_of_nonneg_left he h.pos.le))) hp
  have hi := mul_lt_mul_of_pos_right h.large hb
  have hu : y*((u*y^c.card-1)*terminalProd (-u) z c) ≤ a*starProd (-u) y z c := by
    have hw := mul_le_mul h.bound ht (mul_pos (pow_pos hy _) hp).le
      (zero_lt_one.trans ha).le
    linarith [mul_pos hy hp]
  rw [absDark_eq,absDark_eq]
  have hk := mul_pos (zero_lt_one.trans ha) hs
  exact ⟨by linarith,by linarith,by linarith⟩

def absList (u y z a k : ℚ) (s : Side) := ((zeroRows s).map (absDark u y z a k)).prod

lemma Test.list_bound (h : Test u y z a) {s : Side} (hs : zeroRows s ≠ 0) :
    0 < absList u y z a 1 s ∧ absList u y z a 1 s < absList u y z a y s ∧
    absList u y z a y s ≤ 2^(zeroRows s).card * absList u y z a 1 s := by
  have aux (l : Multiset Row) (hc : ∀ c ∈ l, 0 < c.card) :
      0 < (l.map (absDark u y z a 1)).prod ∧
      (l.map (absDark u y z a 1)).prod ≤ (l.map (absDark u y z a y)).prod ∧
      (l.map (absDark u y z a y)).prod ≤ 2^l.card * (l.map (absDark u y z a 1)).prod ∧
      (l ≠ 0 → (l.map (absDark u y z a 1)).prod < (l.map (absDark u y z a y)).prod) := by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons c l ih =>
      obtain ⟨p,e,f⟩ := h.child_bound (hc c (Multiset.mem_cons_self _ _))
      obtain ⟨pl,el,fl,_⟩ := ih (fun d hd => hc d (Multiset.mem_cons_of_mem hd))
      have strict := (mul_lt_mul_of_pos_right e pl).trans_le
        (mul_le_mul_of_nonneg_left el (p.trans e).le)
      rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons,
        Multiset.card_cons,pow_succ',mul_mul_mul_comm (2:ℚ)]
      exact ⟨mul_pos p pl,strict.le,mul_le_mul f fl (pl.le.trans el)
        (by positivity),fun _ => strict⟩
  obtain ⟨p,_,e,f⟩ := aux (zeroRows s) (fun _ hc => zero_size hc)
  exact ⟨p,f hs,e⟩

end D7.State

