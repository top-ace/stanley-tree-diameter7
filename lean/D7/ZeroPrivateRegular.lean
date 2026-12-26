import D7.ZeroPrivateLeading

/-!
# Identifying the opposite zero rows at positive effective degree

All root labels, including that of the positive centre, enter only
through their joint product. The observed zero-child count and total
terminal count are enough to clear the remaining factors, independently
of the two centre degrees.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side}

def singleSample (s t : Trunk.Side) : R := singleTest X (C 3) (C (1/2)*(1+X)) s t

lemma single_eval (x : ℚ) (s t : Trunk.Side) :
    eval x (singleSample s t) = singleTest x 3 ((1/2)*(1+x)) s t := by
  have e : eval x (singleCorrection (C (1/2)*(1+X) : R) t) = singleCorrection ((1/2)*(1+x)) t := by
    unfold singleCorrection
    split_ifs <;> simp [eval_mul,eval_pow]
  simp only [singleSample,singleTest,eval_add,eval_mul,eval_X,e]
  unfold selectedMass terminalProd
  simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map]

lemma single_detect (s t : Trunk.Side) :
    singleTest 0 3 (1/2:ℚ) s t = 0 ↔ effective t ≠ 0 := by
  rw [singleTest,zero_mul,zero_mul,add_zero,mul_eq_zero,or_iff_right (mass_zero_pos s).ne']
  by_cases h : effective t=0
  · simp [singleCorrection,h]
  simp [singleCorrection,h]

lemma Quiet.effective (e : Quiet s t u v) (h : 2≤countBright s t) :
    State.effective t ≠ 0 ↔ State.effective v ≠ 0 := by
  have k : singleSample s t = singleSample u v := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro x hx
    change 0<x at hx
    change eval x _ = eval x _
    rw [single_eval,single_eval]
    exact e.test (.inl h) _ _ _ hx.ne' (by ring)
  have he := congrArg (eval 0) k
  simp only [single_eval,add_zero,mul_one] at he
  rw [←single_detect s,←single_detect u,he]

def totalRootCode (z : ℚ) (s t : Trunk.Side) := z^leaves t * (rootCode z s * rootCode z t)

lemma Quiet.total_root (e : Quiet s t u v) (z : ℚ) :
    totalRootCode z s t = totalRootCode z u v := by
  have k := congrArg (fun l => (l.map fun p : Kind => z^p.2).prod) e.all_lit
  simpa only [allLit,litKinds,Multiset.map_cons,Multiset.prod_cons,Multiset.map_add,
    Multiset.prod_add,Multiset.map_map,Function.comp_def,childType,totalRootCode,rootCode,
    centreType] using k

lemma Quiet.scales (e : Quiet s t u v) (d b : ℚ) :
    scaleCode d b s * scaleCode d b t = scaleCode d b u * scaleCode d b v := by
  have k := congrArg Multiset.card e.trees.tips
  rw [Multiset.card_add,Multiset.card_add] at k
  simp only [scaleCode,e.empty,e.empty',Multiset.card_zero,pow_zero,one_mul,add_zero,e.counts]
  rw [mul_left_comm,mul_left_comm (b^(terminals u).card),pow_add,pow_add,
    ←mul_assoc (b^(terminals s).card),←mul_assoc (b^(terminals u).card),←pow_add,←pow_add,k,pow_add,pow_add]

lemma single_code_sample {d b : ℚ} (hd : 0<d) (hb : 0<b) (ht : effective t≠0) :
    b⁻¹ * totalRootCode (1+d) s t * atPair d b (codeTerms s t) =
      (scaleCode d b s * scaleCode d b t) * singleTest b⁻¹ (1+d) ((1+b⁻¹)/d) s t := by
  rw [←active_joint,_root_.map_mul,totalRootCode,
    show ∀ x y a b c d : ℚ, x*(y*(a*b))*(c*d)=x*y*((a*c)*(b*d)) by intros;ring,
    selected_scale hb hd,selected_scale hb hd,singleTest,singleCorrection,ite_eq_right ht]
  ring

theorem Quiet.regular_rows (e : Quiet s t u v) (ht : State.effective t≠0) (hv : State.effective v≠0) :
    zeroRows t=zeroRows v := by
  have H : codeTerms s t = codeTerms u v := by
    apply positive_ext
    intro d b hd hb
    have h0 := zero_lt_one.trans hb
    have he : (1+d-1)*((1+b⁻¹)/d) = 1+b⁻¹ := by
      rw [add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
    have hn (s : Trunk.Side) : 0 < rootCode (1+d) s :=
      rational_prod_pos _ _ (by intros;positivity)
    have hl : 0 < totalRootCode (1+d) s t :=
      mul_pos (by positivity) (mul_pos (hn s) (hn t))
    apply mul_left_cancel₀ (mul_pos (inv_pos.mpr h0) hl).ne'
    rw [single_code_sample hd h0 ht,e.total_root,single_code_sample hd h0 hv,e.scales,
      e.test (.inr ⟨ht,hv⟩) _ _ _ (inv_ne_zero h0.ne') he]
  unfold codeTerms at H
  have k := le_antisymm (crest_compare_linear _ _ (valid_joint s t) (valid_joint u v) H)
    (crest_compare_linear _ _ (valid_joint u v) (valid_joint s t) H.symm)
  simpa only [e.empty,e.empty',zero_add] using k

end D7.Zero
