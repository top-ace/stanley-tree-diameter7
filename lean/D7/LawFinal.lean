import D7.LawLink

/-! # A simultaneous first coefficient for the actual marked responses -/
noncomputable section
open Filter
namespace D7.Arc
open Trunk Pole SeriesOps Initial Deck

variable {j d : ℕ} {A B : Bag}

lemma stable_coeff (T : Table j) (hd : 0<d) {v : Mon}
    (h : ∀ p∈(collect T).terms, toLex v<toLex (barrier j p)) (N : ℕ) :
    MvPowerSeries.coeff v (totalLevel T d N)=MvPowerSeries.coeff v (principal (collect T)) := by
  induction N with
  | zero => rw [total_zero _ hd]
  | succ n ih =>
    rw [←ih]
    by_contra ne
    obtain ⟨p,hp,e⟩ := rise_late T hd n ne
    exact (h p hp).not_ge e.le

theorem common_initial (l : Layer j A) (r : Layer j B) (n : A≠B) :
    coherent (Seat.responseAt A B) := by
  obtain ⟨T,u,f⟩ := as_input l r n
  obtain ⟨m,c,h,low⟩ := earliest (collect T)
  refine ⟨value A B,fun d hd => (linked l r hd u f).mono (fun _ e => e.2),m,c,?_⟩
  intro d hd
  obtain ⟨N,eq,_⟩ := (linked l r hd u f).exists
  rw [←eq]
  exact ⟨(stable_coeff T hd low N).trans h.1,h.2.1,fun v hv =>
    (stable_coeff T hd (fun p hp => hv.trans (low p hp)) N).trans (h.2.2 v hv)⟩

theorem common : RowRec.CommonLaw := law_of common_initial

end D7.Arc
