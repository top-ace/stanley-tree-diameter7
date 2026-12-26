import D7.QuietWidths

/-! # Matching both positive centre types with their correct sides -/
noncomputable section
namespace D7.Quiet
open Trunk State

variable {s t u v : Side}

structure Aligned (s t u v : Side) : Prop extends Singular s t u v where
  paired : Paired s t u v

lemma Aligned.left_label (e : Aligned s t u v) : Trunk.leaves s=Trunk.leaves u :=
  congrArg Prod.snd e.paired.first

lemma Aligned.right_label (e : Aligned s t u v) : Trunk.leaves t=Trunk.leaves v :=
  congrArg Prod.snd e.paired.second

lemma Aligned.direct_known (e : Aligned s t u v) : direct t=direct v := by
  obtain ⟨a,b⟩ := e.paired.count e.lit
  rw [zero_widths,zero_widths] at a b
  exact e.direct_quiet e.paired.noT (e.span_sum (by rw [a,b,e.left_label,e.right_label]))

lemma Aligned.widths_eq (e : Aligned s t u v) : widths s=widths u ∧ widths t=widths v :=
  e.paired.sizes e.lit ((bare_parts e.es).1.trans (bare_parts e.eu).1.symm) e.direct_known

lemma Aligned.turn (e : Aligned s t u v) (hd : direct t=0) : Aligned t s v u := by
  have hn : direct v=0 := e.direct_known.symm.trans hd
  have h := Zero.exchange_left (Zero.exchange_right e.compare)
  have p := e.paired
  exact ⟨⟨h,⟨e.lit.2,e.lit.1⟩,e.dt,e.ds,by simp [effective,hd,p.noT],
    by simp [effective,hn,p.noV]⟩,⟨h,p.second,p.first,Nat.pos_of_ne_zero e.lit.2,
    Ne.symm p.distinct,p.noT,p.noS,p.noV,p.noU⟩⟩

lemma align (m : Singular s t u v) (h : positive t=0) (ne : Trunk.leaves s≠Trunk.leaves t) :
    Aligned s t u v ∨ Aligned s t v u := by
  have hh := m.heads
  rw [centres,centres,Multiset.singleton_add,Multiset.singleton_add] at hh
  have k : centreType s∈(centreType u ::ₘ ({centreType v}:Multiset Kind)) := by rw [←hh];simp
  have ns := (bare_parts m.es).2
  have nu := (bare_parts m.eu).2
  have nv := m.quiet h
  rcases (show centreType s=centreType u ∨ centreType s=centreType v by simpa using k) with eq|eq
  · rw [eq] at hh
    exact .inl ⟨m,⟨m.compare,eq,Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp hh),
      Nat.pos_of_ne_zero m.lit.1,ne,ns,h,nu,nv⟩⟩
  rw [eq,show (centreType u ::ₘ ({centreType v}:Multiset Kind))={centreType v,centreType u}
    from Multiset.cons_swap _ _ 0] at hh
  have p : Paired s t v u := ⟨Zero.exchange_right m.compare,eq,
    Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp hh),
    Nat.pos_of_ne_zero m.lit.1,ne,ns,h,nv,nu⟩
  have d := (p.length m.lit).1
  rw [(bare_parts m.es).1,Multiset.card_zero] at d
  exact .inr ⟨⟨p.trees,m.lit,m.ds,m.dt,m.es,by simp [effective,nv,d.symm]⟩,p⟩

end D7.Quiet
