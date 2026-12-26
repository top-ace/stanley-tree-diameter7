import D7.StateDeform

/-!
# The leading coefficient at two positive centres

The effective exponent of a centre excludes its zero children.
The common factor is retained, so the statement remains valid
at parameter values where that factor vanishes.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable (a b y : ℚ)

def darkScale (s : Side) :=
  (y*b-a)^(zeroRows s).card * (y-1)^darkCount s

def litScale (s : Side) := ((positive s).map fun p => leadRow a b y p.2).prod

def sideScale (s : Side) := litScale a b y s * darkScale a b y s

def centreFactor (s : Side) :=
  residue a (direct s) - y^effective s * residue b (direct s)

lemma zero_size {s : Side} {c : Row} (hc : c ∈ zeroRows s) : 0 < c.card := by
  obtain ⟨l,hl,rfl⟩ := Multiset.mem_map.mp hc
  exact Multiset.card_pos.mpr (Multiset.mem_filter.mp (Multiset.mem_filter.mp hl).1).2

lemma lit_at_zero (w : ℚ) (p : Tag) : eval 0 (litPulse a b y w p) = leadRow a b y p.2 := by
  simp [litPulse,leadRow,pulse,eval_mul,eval_pow,shrunk_zero]
  ring

lemma star_at_zero (c : Row) :
    eval 0 (starProd (pulse a) (C y) (1+X) c) = (y-1)^c.card := by
  simp [starProd,eval_multiset_prod,Multiset.map_map,pulse,eval_mul,eval_pow,
    Multiset.map_const',sub_eq_add_neg]

lemma dark_at_zero (k w : ℚ) {c : Row} (hc : 0 < c.card) :
    eval 0 (darkPulse a b y k w c) = (y*b-a) * (y-1)^c.card := by
  rw [darkPulse,darkTerm,shrink,shrink]
  simp [shiftG,eval_mul,eval_pow,hc.ne',star_at_zero]

lemma darkProduct_zero (k w : ℚ) (s : Side) :
    eval 0 (darkProduct a b y k w s) = darkScale a b y s := by
  rw [darkProduct,eval_multiset_prod,Multiset.map_map]
  have e : (zeroRows s).map (eval 0 ∘ darkPulse a b y k w) =
      (zeroRows s).map (fun c => (y*b-a) * (y-1)^c.card) :=
    Multiset.map_congr rfl fun _ hc => dark_at_zero a b y k w (zero_size hc)
  rw [e,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate,
    product_powers,darkScale,darkCount]

lemma reducedTerm_zero (k w : ℚ) (s : Side) :
    eval 0 (reducedTerm a b y k w s) = residue w (direct s) * sideScale a b y s := by
  simp only [reducedTerm,eval_mul,shrunk_zero,darkProduct_zero,eval_multiset_prod,
    Multiset.map_map,Function.comp_def,lit_at_zero,sideScale,litScale,mul_assoc]

lemma unselected_zero (s : Side) :
    eval 0 (unselected a b y s) = residue a (direct s) * sideScale a b y s :=
  reducedTerm_zero _ _ _ _ _ _

lemma selected_zero (s : Side) :
    eval 0 (selected a b y s) =
      y^effective s * residue b (direct s) * sideScale a b y s := by
  simp [selected,eval_mul,eval_pow,reducedTerm_zero,mul_assoc]

lemma centrePulse_zero (w : ℚ) (s : Side) :
    eval 0 (centrePulse a b y w s) = centreFactor a b y s * sideScale a b y s := by
  rw [centrePulse,eval_add,eval_mul,unselected_zero,selected_zero,centreFactor]
  simp only [pulse,eval_sub,eval_mul,eval_C,eval_X,eval_one]
  ring

lemma treePulse_zero (s t : Side) :
    eval 0 (treePulse a b y s t) =
      sideScale a b y s * sideScale a b y t *
      centreFactor a b y s * centreFactor a b y t := by
  simp only [treePulse,eval_add,eval_mul,unselected_zero,selected_zero,centrePulse_zero,
    pulse,eval_sub,eval_C,eval_X,eval_one,centreFactor]
  ring

theorem positive_leading {s t : Side} (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0) :
    (deformation a b y s t).coeff (litCount s + litCount t) =
      y * (sideScale a b y s * sideScale a b y t *
      centreFactor a b y s * centreFactor a b y t) := by
  rw [deformation_factor a b y hs ht,coeff_X_pow_mul',ite_eq_left le_rfl,
    Nat.sub_self,coeff_C_mul,coeff_zero_eq_eval_zero,treePulse_zero]

end D7.State

