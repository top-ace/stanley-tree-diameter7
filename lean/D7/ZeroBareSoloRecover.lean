import D7.ZeroBareSoloSwitch

/-!
# Recovering the unique positive child and the remaining star

When the distinguished centre has no direct terminal its degree is
known. Otherwise the coefficient of the label sum is nonzero for all
z > 2. In either case the additional singleton terms agree, leaving
exactly the same mass equation as in the larger case.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side} {j k : Tag}

lemma switch_bound (s : Trunk.Side) : |emptySwitch s| ≤ 1 := by
  by_cases h : direct s=0
  · rw [switch_on h,abs_one]
  rw [switch_off h,abs_zero];exact zero_le_one

lemma key_nz (s : Trunk.Side) {q : ℕ} (hq : 0 < q) {z : ℚ} (hz : 2<z) :
    emptySwitch s - signedPower q z ≠ 0 := by
  have h : 1 < |signedPower q z| := by
    rw [signedPower,abs_mul,abs_pow,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_pos (by linarith : 0 < z-1)]
    exact one_lt_pow₀ (by linarith) hq.ne'
  intro h'
  rw [←sub_eq_zero.mp h'] at h
  exact (switch_bound s).not_gt h

lemma StarSolo.switch_eq (m : StarSolo s t u v j k) : emptySwitch t=emptySwitch v := by
  by_cases h : direct t=0
  · rw [switch_on h,switch_on (m.switch.mp h)]
  rw [switch_off h,switch_off (mt m.switch.mpr h)]

lemma StarSolo.label_value (m : StarSolo s t u v j k) (ht : direct t≠0)
    {z : ℚ} (hz : 2<z) : labelSum z j.2=labelSum z k.2 := by
  have hp := Multiset.card_pos.mpr m.long
  rw [zero_widths] at hp
  have h := key_nz s hp hz
  have h' : z≠1 := by linarith
  by_cases hc : j.2.card=1
  · have f : shortSwitch j.2.card=1 := by simp [hc,shortSwitch]
    have a := m.first_probe h'
    dsimp only at a
    rw [f,one_mul,m.switch_eq,sub_self,mul_zero,add_zero] at a
    exact sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left h)
  have b := m.second_probe h'
  have hn : 2 ≤ j.2.card := by have := m.size;omega
  dsimp only at b
  rw [switch_zero hn,zero_mul,zero_add,←m.switch_eq,switch_off ht,mul_zero,add_zero] at b
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (by linarith : z≠0)) h) b

lemma StarSolo.child_eq (m : StarSolo s t u v j k) : j=k := by
  by_cases h : direct t=0
  · exact m.child_known h (m.switch.mp h)
  refine Prod.ext m.roots_eq (RowRec.curve_injective ?_)
  change labelColumn j.2 = labelColumn k.2
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (2:ℚ)).mono
  intro z hz
  change eval z _ = eval z _
  rw [value_sample,value_sample]
  exact m.label_value h hz

lemma StarSolo.rare (m : StarSolo s t u v j k) (x z a : ℚ) :
    rarePart x z a t s = rarePart x z a v u := by
  have h : (0:ℚ)^(direct t).card=0^(direct v).card := m.switch_eq
  simp only [rarePart,rare_shape,third_shape,m.child,m.child',m.child_eq,m.none,m.none',
    m.darks,m.direct_count,State.width_empty m.short,State.width_empty m.short',h]

lemma StarSolo.mass (m : StarSolo s t u v j k) : MassPair t s v u := by
  refine ⟨m.flip.compare,m.flip.dark,m.flip.roots,?_⟩
  intro x z a hx ha
  have e := m.high_value x z a ha
  rw [m.rare] at e
  exact mul_left_cancel₀ (pow_ne_zero _ hx) (add_right_cancel e)

theorem StarSolo.rows_eq (m : StarSolo s t u v j k) :
    zeroRows t + zeroRows s = zeroRows v + zeroRows u := by
  have ht := Multiset.card_pos.mpr m.long
  rw [zero_widths] at ht
  have he : direct s=0 ↔ direct u=0 := by
    rw [←Multiset.card_eq_zero,←Multiset.card_eq_zero,m.direct_count]
  by_cases nt : 1 < (zeroRows s).card ∨ direct s ≠ 0
  · have nv : 1 < (zeroRows u).card ∨ direct u ≠ 0 :=
      nt.imp (fun h => h.trans_eq m.darks) (mt he.mpr)
    have ps : Passive s := ⟨m.none,ht,nt⟩
    have pu : Passive u := ⟨m.none',ht.trans_eq m.darks,nv⟩
    have eq := m.mass.coupled m.opp.1 m.opp.2 ps pu
    have hp := (active_extracted ps pu eq).2.1
    have e := m.align_of_weight (m.weight_from_packets m.none m.none' hp)
    obtain ⟨l,r,_⟩ := m.mass.corrected m.opp.1 m.opp.2 ps pu (congrArg₂ (·+·) e.sizesB e.sizesA)
    rw [l,r]
  have hd : direct s=0 := not_not.mp (fun h => nt (.inr h))
  have hs : (zeroRows s).card=1 := by omega
  exact m.mass.clean_rows ⟨clean_lit m.opp.1,solitary_clean m.none hs hd⟩
    ⟨clean_lit m.opp.2,solitary_clean m.none' (m.darks.symm.trans hs) (he.mp hd)⟩

theorem StarSolo.recover (m : StarSolo s t u v j k) :
    allChildren s t = allChildren u v := by
  apply Trunk.combine
  · rw [add_comm,add_comm (zeroRows u),m.rows_eq]
  rw [m.child,m.child',m.none,m.none',m.child_eq]

end D7.Zero
