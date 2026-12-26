import D7.RowRecDouble

/-!
# The first change of an unordered pair

Use the exact identity a(a+b-u-v)=(ab-uv)+(a-u)(a-v), first before
and then after the linear operator. This avoids formal logarithms and
keeps both alignments in one common coefficient domain.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

structure EqualData (A B U V : Side) : Prop where
  equalB : profile A=profile B
  equalU : profile A=profile U
  equalV : profile A=profile V
  positive : ∀ p ∈ profile A, 0<p
  mixed : Mixed (profile A)
  singles : ∀ p, (profile A).count p=1 → group (A+B) p=group (U+V) p
  productEq : G labels A*G labels B=G labels U*G labels V

def sumChange (z : ℕ → ℚ) (A B U V : Side) :=
  (input z A+input z B)-(input z U+input z V)

variable {A B U V : Side} {z : ℕ → ℚ} {j l : ℕ}

lemma EqualData.total (e : EqualData A B U V) : profile (A+B)=profile (U+V) := by
  rw [profile_add,profile_add,←e.equalB,←e.equalU,←e.equalV]

lemma EqualData.swap (e : EqualData A B U V) : EqualData A B V U where
  equalB := e.equalB
  equalU := e.equalV
  equalV := e.equalU
  positive := e.positive
  mixed := e.mixed
  singles := by rw [add_comm V U]; exact e.singles
  productEq := e.productEq.trans (mul_comm _ _)

lemma before_identity (z : ℕ → ℚ) (A B U V : Side) :
    input z A * sumChange z A B U V =
      (input z (A+B)-input z (U+V)) + (input z A-input z U)*(input z A-input z V) := by
  rw [sumChange,input_add,input_add]
  ring

lemma after_identity (z : ℕ → ℚ) (e : EqualData A B U V) :
    trim z (input z A) * trim z (sumChange z A B U V) =
      trim z (input z A-input z U)*trim z (input z A-input z V) := by
  rw [sumChange,trim_sub,trim_add,trim_add,trim_sub,trim_sub]
  linear_combination trim_product z e.productEq

lemma start_sum (z : ℕ → ℚ) (e : EqualData A B U V) :
    jet 0 (sumChange z A B U V)=0 := by
  rw [sumChange,jet_sub,jet_add,jet_add,jet_base,jet_base,jet_base,jet_base,
    ←e.equalB,←e.equalU,←e.equalV,sub_self]

lemma before_low (e : EqualData A B U V) (hj : First z A U j) (hl : First z A V l)
    {i : ℕ} (hi : 0 < i) (lt : i<j+l)
    (hs : Before i (sumChange z A B U V)) (low : earlier z (A+B) (U+V) i) :
    jet i (sumChange z A B U V)=0 ∧ ∀ p, change z (A+B) (U+V) i p=0 := by
  have hu := jet_before e.equalU hj.2.1
  have hv := jet_before e.equalV hl.2.1
  have b := congrArg (jet i) (before_identity z A B U V)
  rw [jet_start hs,jet_base,jet_add,jet_mul_lt hu hv lt,add_zero,
    normalized_jet e.total hi low,profile_add,←e.equalB] at b
  have a := congrArg (jet i) (after_identity z e)
  rw [jet_start (trim_before z hs),trim_base,trim_first z hs,
    jet_mul_lt (trim_before z hu) (trim_before z hv) lt] at a
  have hsup := entries_support e.total low
  rw [profile_add,←e.equalB] at hsup
  obtain ⟨hz,hw⟩ := early_total e.mixed hi hsup b
    ((mul_eq_zero.mp a).resolve_left (base_trim_ne e.mixed.pos))
  exact ⟨hz,fun p => (mul_eq_zero.mp (hw p)).resolve_left (scalar_ne hi)⟩

lemma all_low (e : EqualData A B U V) (hj : First z A U j) (hl : First z A V l) :
    Before (j+l) (sumChange z A B U V) ∧ earlier z (A+B) (U+V) (j+l) := by
  have h (i : ℕ) : i<j+l → jet i (sumChange z A B U V)=0 ∧
      (0 < i → ∀ p, change z (A+B) (U+V) i p=0) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro lt
      rcases eq_zero_or_pos i with rfl|hi
      · exact ⟨start_sum z e,fun h => False.elim (lt_irrefl _ h)⟩
      have hh := before_low e hj hl hi lt
        (fun n hn => (ih n hn (hn.trans lt)).1)
        (fun n h₁ hn => (ih n hn (hn.trans lt)).2 h₁)
      exact ⟨hh.1,fun _ => hh.2⟩
  exact ⟨fun i hi => (h i hi).1,fun i hi lt => (h i lt).2 hi⟩

def leadSum (z : ℕ → ℚ) (A B U V : Side) (k : ℕ) :=
  jet k (sumChange z A B U V)

theorem initial_identity (e : EqualData A B U V) (hj : First z A U j) (hl : First z A V l) :
    base (profile A) * leadSum z A B U V (j+l) =
      column (profile A+profile A) (j+l) (entries z (A+B) (U+V) (j+l)) +
      column (profile A) j (entries z A U j)*column (profile A) l (entries z A V l) := by
  obtain ⟨hs,low⟩ := all_low e hj hl
  have b := congrArg (jet (j+l)) (before_identity z A B U V)
  rw [jet_start hs,jet_base,jet_add,
    jet_mul_eq (jet_before e.equalU hj.2.1) (jet_before e.equalV hl.2.1),
    normalized_jet e.total (add_pos hj.1 hl.1) low,profile_add,←e.equalB,
    normalized_jet e.equalU hj.1 hj.2.1,normalized_jet e.equalV hl.1 hl.2.1] at b
  exact b

theorem initial_cross (e : EqualData A B U V) (hj : First z A U j) (hl : First z A V l) :
    (base (profile A)).divX * (leadSum z A B U V (j+l)).divX =
      (column (profile A) j (entries z A U j)).divX *
        (column (profile A) l (entries z A V l)).divX := by
  have hs := (all_low e hj hl).1
  have hu := jet_before e.equalU hj.2.1
  have hv := jet_before e.equalV hl.2.1
  have a := congrArg (jet (j+l)) (after_identity z e)
  rw [jet_start (trim_before z hs),trim_base,trim_first z hs,
    jet_mul_eq (trim_before z hu) (trim_before z hv),trim_first z hu,trim_first z hv,
    normalized_jet e.equalU hj.1 hj.2.1,normalized_jet e.equalV hl.1 hl.2.1] at a
  exact a

theorem interaction_order (e : EqualData A B U V) (hj : First z A U j) (hl : First z A V l) :
    j+l < (profile A).card := by
  by_contra! le
  have high {W : Side} (hw : profile A=profile W) :
      (jet (j+l) (input z W)).divX=0 :=
    high_div_zero z W (by rw [hw,profile_card] at le; exact le)
  have h := initial_cross e hj hl
  rw [leadSum,sumChange,jet_sub,jet_add,jet_add,div_sub,divX_add,divX_add,
    high rfl,high e.equalB,high e.equalU,high e.equalV,sub_self,mul_zero] at h
  exact mul_ne_zero (first_visible e.equalU e.mixed hj)
    (first_visible e.equalV e.mixed hl) h.symm

end D7.RowRec
