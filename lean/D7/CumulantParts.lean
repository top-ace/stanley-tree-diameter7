import D7.CumulantRing

/-!
# Recurrence for the two exposed parts of a cumulant

The Euler logarithmic derivative gives the singleton coefficient
(-1)^(j-1) j! and the one-block coefficient j. Antidiagonals count
positions even when their values are identical.
-/
noncomputable section
namespace D7.Pole
open Trunk

def Kernel (h : ℕ) (K : Row → Laurent) :=
  ∀ L, FD.conv (block h) K L=L.card • block h L

def only (L : Row) := L.antidiagonal.filter fun p => p.1≠0
def sign : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n+2 => -((n:ℚ)+2)*sign (n+1)

lemma sign_ne {n : ℕ} (h : 0<n) : sign n≠0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => exact one_ne_zero
    | k+2 => rw [sign]; exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) (ih _ (by omega) (by omega))

lemma sign_eq {n : ℕ} (h : 2≤n) : sign n=-(n:ℚ)*sign (n-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm 2,sign]
  simp

lemma antidiag_left (L : Row) : L.antidiagonal.map Prod.fst=L.powerset := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons i L ih =>
    rw [Multiset.antidiagonal_cons,Multiset.map_add,Multiset.powerset_cons,←ih,
      Multiset.map_map,Multiset.map_map,Multiset.map_map]
    rfl

lemma one_left (L : Row) :
    ((only L).filter (fun p => p.1.card=1)).card=L.card := by
  have h : (only L).filter (fun p => p.1.card=1)=
      L.antidiagonal.filter (fun p => p.1.card=1) := by
    rw [only,Multiset.filter_filter]
    apply Multiset.filter_congr
    intro p _
    exact and_iff_left_of_imp (fun q => fun e => by simp [e] at q)
  have eq := FD.select_card L 1
  rw [←antidiag_left,Multiset.filter_map] at eq
  rw [h,←Multiset.card_map Prod.fst]
  change (((L.antidiagonal.filter ((fun a : Row => a.card=1) ∘ Prod.fst)).map Prod.fst).card)=_
  rw [eq,Multiset.card_powersetCard,Nat.choose_one_right]

lemma restricted_sum (L : Row) (f : Row × Row → ℚ) (a : ℚ)
    (h : ∀ p∈only L, f p=if p.1.card=1 then a else 0) :
    ((only L).map f).sum=L.card*a := by
  have eq (S : Multiset (Row × Row)) :
      (S.map (fun p => if p.1.card=1 then a else 0)).sum=
        ((S.filter (fun p => p.1.card=1)).card:ℚ)*a := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons p S ih =>
      by_cases k : p.1.card=1 <;> simp [ih,k]; ring
  rw [Multiset.map_congr rfl h,eq,one_left]

variable {K : Row → Laurent} {h : ℕ}

lemma Kernel.rest (k : Kernel h K) (L : Row) : K L=
    L.card • block h L-((only L).map fun p => block h p.1*K p.2).sum := by
  have e := k L
  rw [FD.conv,FD.parts,Multiset.map_cons,Multiset.sum_cons,block_nil,one_mul] at e
  exact eq_sub_of_add_eq e

lemma Kernel.empty (k : Kernel h K) : K 0=0 := by
  simpa [FD.conv,block_nil] using k 0

lemma Kernel.one (k : Kernel h K) {L : Row} (len : L.card=1) : K L=single h L := by
  have z : ((only L).map fun p => block h p.1*K p.2).sum=0 := by
    apply Multiset.sum_eq_zero
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨eq,ne⟩ := Multiset.mem_filter.mp hp
    have := FD.split_size eq
    have := Multiset.card_pos.mpr ne
    rw [Multiset.card_eq_zero.mp (show p.2.card=0 by omega),k.empty,mul_zero]
  rw [k.rest,z,len,one_smul,sub_zero]
  obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp len
  simp [block,single]

def Blind (h : ℕ) (L : Row) (q : Laurent →+ ℚ) :=
  ∀ P : Row, valid P → P.sum=L.sum → 1<P.card → P.card<L.card → q (term h L P)=0

def pref (h : ℕ) (L : Row) (q : Laurent →+ ℚ) := q.comp (AddMonoidHom.mulLeft (block h L))

lemma pref_apply (h : ℕ) (A B P : Row) (q : Laurent →+ ℚ) :
    pref h A q (term h B P)=q (term h (A+B) (A.sum ::ₘ P)) := by
  exact congrArg q (block_term h A B P)

lemma Blind.next {A B : Row} {q : Laurent →+ ℚ} (u : Blind h (A+B) q)
    (a : valid A) (ne : A≠0) : Blind h B (pref h A q) := by
  intro P v e n l
  rw [pref_apply]
  apply u
  · intro x hx
    rcases Multiset.mem_cons.mp hx with rfl|t
    · exact valid_sum a ne
    exact v x t
  · rw [Multiset.sum_cons,Multiset.sum_add,e]
  · rw [Multiset.card_cons];omega
  have := Multiset.card_pos.mpr ne
  rw [Multiset.card_cons,Multiset.card_add]
  omega

end D7.Pole
