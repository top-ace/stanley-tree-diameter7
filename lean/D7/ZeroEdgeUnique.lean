import D7.ZeroEdgePole

/-!
# Independence of the endpoint shares

The identity is multiplied by the product of the distinct denominators,
one per type. At the separating pole of a maximal nonzero coefficient
all other terms vanish. The same argument with all second coordinates
zero will recover the terminal labels from their shares.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {F : Type} [Field F] (z : F) (S : Finset Kind) (c : Kind → F)

def typedBase := ∏ k ∈ S, typePole z k

def typedTerm (k : Kind) :=
  typePower z k * C (c k) * typedBase z (S.erase k)

variable {S}

lemma typed_clear {k : Kind} (hk : k ∈ S) (hp : 0 < k.1) :
    typeShare (varY F) (constY z) k * constY (c k) * embedY F (typedBase z S) =
      embedY F (typedTerm z S c k) := by
  have he : typedBase z (S.erase k) * typePole z k = typedBase z S :=
    Finset.prod_erase_mul _ _ hk
  rw [typeShare,response,edge_weight_form,←_root_.map_one (embedY F),←_root_.map_sub,
    ←typePole,←he,_root_.map_mul,typedTerm,_root_.map_mul,_root_.map_mul,constY]
  have hn := embedY_ne (type_den_ne z hp)
  field_simp

lemma typed_zero (hp : ∀ k ∈ S, 0 < k.1)
    (he : ∑ k ∈ S, typeShare (varY F) (constY z) k * constY (c k) = 0) :
    ∑ k ∈ S, typedTerm z S c k = 0 := by
  apply embedY_inj F
  rw [map_sum,map_zero]
  have h := congrArg (· * embedY F (typedBase z S)) he
  rw [Finset.sum_mul,zero_mul] at h
  exact (Finset.sum_congr rfl (fun i hi => (typed_clear z c hi (hp i hi)).symm)).trans h

lemma term_else {k j : Kind} (hk : k ∈ S) (hne : j ≠ k)
    {a : AlgebraicClosure F} (ha : poleEval a (typePower z k) = 1) :
    poleEval a (typedTerm z S c j) = 0 := by
  have ht : k ∈ S.erase j := Finset.mem_erase.mpr ⟨Ne.symm hne,hk⟩
  rw [typedTerm,_root_.map_mul,typedBase,map_prod,Finset.prod_eq_zero ht,mul_zero]
  rw [typePole,_root_.map_sub,ha,_root_.map_one,sub_self]

lemma term_chosen {k : Kind} {a : AlgebraicClosure F}
    (ha : poleEval a (typePower z k) = 1) (hc : c k ≠ 0)
    (he : ∀ j ∈ S, poleEval a (typePower z j) = 1 → j=k) :
    poleEval a (typedTerm z S c k) ≠ 0 := by
  rw [typedTerm,_root_.map_mul,_root_.map_mul,ha,one_mul,
    show poleEval a (C (c k)) = algebraMap F _ (c k) from eval₂_C _ _,typedBase,map_prod]
  refine mul_ne_zero ((_root_.map_ne_zero _).mpr hc) (Finset.prod_ne_zero_iff.mpr ?_)
  intro j hj
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hj
  rw [typePole,_root_.map_sub,_root_.map_one,sub_ne_zero]
  exact fun ee => hne (he j hm ee)

theorem type_shares_independent [CharZero F] (hz : z ≠ 0) (hp : ∀ k ∈ S, 0 < k.1)
    (hsep : Function.Injective (fun i : ℕ => z^i) ∨ ∀ k ∈ S, k.2 = 0)
    (he : ∑ k ∈ S, typeShare (varY F) (constY z) k * constY (c k) = 0) :
    ∀ k ∈ S, c k = 0 := by
  classical
  intro i hi
  by_contra h
  let T := S.filter fun k => c k ≠ 0
  have tt (k : Kind) (h : k ∈ T) := Finset.mem_filter.mp h
  have eq : ∑ k ∈ T, typeShare (varY F) (constY z) k * constY (c k) = 0 := by
    refine Eq.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_) he
    intro k hk hne
    have e : c k=0 := by_contra fun a => hne (Finset.mem_filter.mpr ⟨hk,a⟩)
    simp [e,constY]
  have hn : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩⟩
  obtain ⟨k,hk,large⟩ := Finset.exists_max_image T Prod.fst hn
  have pos : ∀ j ∈ T, 0 < j.1 := fun j hj => hp j (tt j hj).1
  obtain ⟨a,ha,unique⟩ := separating_pole z (pos k hk) hz
  have he' : ∀ j ∈ T, poleEval a (typePower z j) = 1 → j=k := by
    intro j hj
    exact unique j (pos j hj) (large j hj)
      (hsep.imp_right (fun v => ⟨v k (tt k hk).1,v j (tt j hj).1⟩))
  have q := congrArg (poleEval a) (typed_zero z c pos eq)
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem k hk] at q
  · exact term_chosen z c ha (tt k hk).2 he' q
  exact fun j _ he => term_else z c hk he ha

end D7.Zero
