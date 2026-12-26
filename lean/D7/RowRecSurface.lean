import D7.RowRecTranslate

/-!
# The first nonzero family of homogeneous coefficients

Choose the maximum w-degree among all E-coefficients. Retain only
the terms of that degree. Their z-degrees are the total degree minus
the sum of the two extracted indices, hence pairwise distinct.
-/

noncomputable section
open Polynomial OrderDual
namespace D7.RowRec
open SeriesOps (MP Invariant)

def face (D : FormPair) (n d : ℕ) := (D.coeff d).coeff n
def activeFace (D : FormPair) (n : ℕ) := D.support.filter fun d => face D n d≠0

structure FormLayer (D : FormPair) (n : ℕ) : Prop where
  pos : ∀ d∈D.support, 0<d
  bound : ∀ d∈D.support, (D.coeff d).natDegree≤n
  nonempty : (activeFace D n).Nonempty
  forms : ∃ r : ℕ → ℕ, Set.InjOn r (activeFace D n:Set ℕ) ∧
    ∀ d∈activeFace D n, face D n d ≠ 0 ∧ Invariant (face D n d) ∧ (face D n d).IsHomogeneous (r d)

theorem first_family {W U : Side} (hu : Seat.Positive U) (neq : W≠U) :
    ∃ n, FormLayer (discrepancy W U) n := by
  classical
  let D := discrepancy W U
  have ne : D≠0 := discrepancy_ne hu neq
  have has : D.support.Nonempty := ⟨_,natDegree_mem_support_of_ne_zero ne⟩
  obtain ⟨i,mem,bound⟩ := Finset.exists_max_image D.support (fun d => (D.coeff d).natDegree) has
  let n := (D.coeff i).natDegree
  have live : i∈activeFace D n :=
    Finset.mem_filter.mpr ⟨mem,leadingCoeff_ne_zero.mpr (mem_support_iff.mp mem)⟩
  have gr := discrepancy_linear W U
  have grades (d : ℕ) (hd : d∈activeFace D n) :
      d+n≤W.card+U.card ∧ (face D n d).IsHomogeneous (W.card+U.card-d-n) := by
    obtain ⟨h,k⟩ := Finset.mem_filter.mp hd
    have t := (le_natDegree_of_mem_supp d h).trans gr.1
    have v : coordsGrade.fibre (W.card+U.card-d) (D.coeff d) := gr.2 d t
    have hn := (le_natDegree_of_mem_supp _ (mem_support_iff.mpr k)).trans v.1
    exact ⟨by omega,v.2 n hn⟩
  refine ⟨n,?_,bound,⟨_,live⟩,fun d => W.card+U.card-d-n,?_,?_⟩
  · intro d hd
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact mem_support_iff.mp hd (discrepancy_zero W U)
  · intro d hd e he same
    have a := (grades d hd).1
    have b := (grades e he).1
    dsimp at same
    omega
  · intro d hd
    obtain ⟨k,g⟩ := Finset.mem_filter.mp hd
    exact ⟨g,discrepancy_invariant W U d n (bound d k),(grades d hd).2⟩

def place : MP →+* Pole.Laurent :=
  (MvPolynomial.aeval (fun i : ℕᵒᵈ => Pole.z (ofDual i))).toRingHom

def readFace (D : FormPair) (n : ℕ) (w : ℕ → Pole.Laurent) :=
  ∑ d∈D.support, place (face D n d)*w d

variable {D : FormPair} {n : ℕ}

lemma face_sum (D : FormPair) (n : ℕ) (w : ℕ → Pole.Laurent) :
    readFace D n w=∑ d∈activeFace D n, place (face D n d)*w d := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro d hd ne
  have eq : face D n d=0 := by_contra fun h => ne (Finset.mem_filter.mpr ⟨hd,h⟩)
  rw [eq,map_zero,zero_mul]

lemma FormLayer.plain (L : FormLayer D n) (law : PlainLaw) : readFace D n Pole.y≠0 := by
  obtain ⟨r,inj,forms⟩ := L.forms
  rw [face_sum]
  exact law L.nonempty (fun d hd => L.pos d (Finset.mem_filter.mp hd).1)
    (face D n) r inj forms

lemma FormLayer.marked (L : FormLayer D n) (law : CommonLaw) {j : ℕ} {A B : Deck.Bag}
    (ha : Pole.Layer j A) (hb : Pole.Layer j B) (ne : A≠B) {t : ℚ} (ht : t≠1) :
    readFace D n (Seat.responseAt A B) ≠
      t • (readFace D n Pole.y * Pole.b 1 * Seat.responseAt A B 1) := by
  obtain ⟨r,inj,forms⟩ := L.forms
  have h := law ha hb ne ht L.nonempty (fun d hd => L.pos d (Finset.mem_filter.mp hd).1)
    (face D n) r inj forms
  rw [face_sum,face_sum,Finset.sum_mul,Finset.sum_mul,Finset.smul_sum,←sub_ne_zero,
    ←Finset.sum_sub_distrib]
  convert h using 1
  apply Finset.sum_congr rfl
  intro d _
  change _=place (face D n d)*_
  simp only [mul_sub,mul_smul_comm,mul_assoc]

end D7.RowRec
