import IU311CategoryDock
import IU311NativeCross

open Set Function Filter Topology
open InvariantsUniversality.GregoryFragment
open InvariantsUniversality.RowCore InvariantsUniversality.RowPermutation
open InvariantsUniversality.Chapter4.Interval1873Gregory
open IU311FiniteSymbols IU311CategoryDock IU311NativeCross
open scoped Classical IU311FiniteSymbols Topology

namespace IU311MarkingCoordinates

/-- Rows in F split into genuinely shared rows in S and private marked
rows in F \\ S. No ambient realization premise is used. -/
noncomputable def markedSplit {S F : Set ℕ} (sub : S ⊆ F) : Rows F ≃ₜ Rows S × Rows (F \ S) where
  toEquiv :=
    ⟨fun x => (fun i => x ⟨i,sub i.property⟩,fun i => x ⟨i,i.property.1⟩),
      fun x i => if h : i.val ∈ S then x.1 ⟨i,h⟩ else x.2 ⟨i,i.property,h⟩,
      by intro x; funext i; dsimp; split <;> rfl,
      by
        intro x; ext i
        · simp [i.property]
        · simp [i.property.2]⟩
  continuous_toFun :=
    (continuous_pi fun i : S => continuous_apply (⟨i,sub i.property⟩ : F)).prodMk
      (continuous_pi fun i : ↥(F \ S) => continuous_apply (⟨i,i.property.1⟩ : F))
  continuous_invFun := by
    apply continuous_pi
    intro i
    change Continuous (fun x : Rows S × Rows (F \ S) =>
      if h : i.val ∈ S then x.1 ⟨i,h⟩ else x.2 ⟨i,i.property,h⟩)
    by_cases h : i.val ∈ S
    · simp only [dite_eq_left h]
      exact (continuous_apply _).comp continuous_fst
    · simp only [dite_eq_right h]
      exact (continuous_apply _).comp continuous_snd

/-- Complement of S is precisely the private marked slots and the
remaining slots of the larger marking. -/
noncomputable def complementarySplit {S F : Set ℕ} (sub : S ⊆ F) :
    Rows Sᶜ ≃ₜ Rows (F \ S) × Rows Fᶜ where
  toEquiv :=
    ⟨fun x => (fun i => x ⟨i,i.property.2⟩,fun i => x ⟨i,fun h => i.property (sub h)⟩),
      fun x i => if h : i.val ∈ F then x.1 ⟨i,h,i.property⟩ else x.2 ⟨i,h⟩,
      by intro x; funext i; dsimp; split <;> rfl,
      by
        intro x; ext i
        · simp [i.property.1]
        · simp [show i.val ∉ F from i.property]⟩
  continuous_toFun :=
    (continuous_pi fun i : ↥(F \ S) => continuous_apply (⟨i,i.property.2⟩ : ↥(Sᶜ))).prodMk
      (continuous_pi fun i : ↥(Fᶜ) => continuous_apply (⟨i,fun h => i.property (sub h)⟩ : ↥(Sᶜ)))
  continuous_invFun := by
    apply continuous_pi
    intro i
    change Continuous (fun x : Rows (F \ S) × Rows Fᶜ =>
      if h : i.val ∈ F then x.1 ⟨i,h,i.property⟩ else x.2 ⟨i,h⟩)
    by_cases h : i.val ∈ F
    · simp only [dite_eq_left h]
      exact (continuous_apply _).comp continuous_fst
    · simp only [dite_eq_right h]
      exact (continuous_apply _).comp continuous_snd

theorem markedSplit_merge {S F : Set ℕ} (sub : S ⊆ F)
    (a : Rows S) (b : Rows (F \ S)) (i : F) :
    (markedSplit sub).symm (a,b) i = if h : i.val ∈ S then a ⟨i,h⟩ else b ⟨i,i.property,h⟩ :=
  rfl

theorem complementarySplit_merge {S F : Set ℕ} (sub : S ⊆ F)
    (b : Rows (F \ S)) (c : Rows Fᶜ) (i : ↥(Sᶜ)) :
    (complementarySplit sub).symm (b,c) i =
      if h : i.val ∈ F then b ⟨i,h,i.property⟩ else c ⟨i,h⟩ := rfl

theorem rowSplit_merge (S : Set ℕ) (a : Rows S) (b : Rows Sᶜ) (i : ℕ) :
    (rowSplit S).symm (a,b) i = if h : i ∈ S then a ⟨i,h⟩ else b ⟨i,h⟩ := rfl

theorem subordinate_split_commutes {S F : Set ℕ} (sub : S ⊆ F)
    (a : Rows S) (b : Rows (F \ S)) (c : Rows Fᶜ) :
    (rowSplit F).symm ((markedSplit sub).symm (a,b),c) =
    (rowSplit S).symm (a,(complementarySplit sub).symm (b,c)) := by
  funext i
  rw [rowSplit_merge,rowSplit_merge]
  by_cases hf : i ∈ F
  · rw [dite_eq_left hf,markedSplit_merge]
    by_cases hs : i ∈ S
    · rw [dite_eq_left hs,dite_eq_left hs]
    · rw [dite_eq_right hs,dite_eq_right hs,complementarySplit_merge,dite_eq_left hf]
  · have hs : i ∉ S := fun hs => hf (sub hs)
    rw [dite_eq_right hf,dite_eq_right hs,complementarySplit_merge,dite_eq_right hf]

theorem project_typical_head {S : Set ℕ} (P : Rows S → Prop)
    (h : ∀ᵇ x : ValueList, P (S.domRestrict x)) : ∀ᵇ u : Rows S, P u := by
  have hp : ∀ᵇ p : Rows S × Rows Sᶜ, P p.1 := by
    have e : ∀ᵇ p : Rows S × Rows Sᶜ, P (S.domRestrict ((rowSplit S).symm p)) :=
      residual_preimage_of_openQuotientMap (rowSplit S).symm.isOpenQuotientMap h
    filter_upwards [e] with p ep
    exact (show S.domRestrict ((rowSplit S).symm p) = p.1 from
      congrArg Prod.fst ((rowSplit S).apply_symm_apply p)) ▸ ep
  filter_upwards [eventually_comeager_sections hp] with u hu
  obtain ⟨_,hu'⟩ := (dense_of_mem_residual hu).nonempty
  exact hu'

theorem actual_typical_head_zero {S : Set ℕ} {A : Family}
    (hzero : Zero (residual ValueList) A S) :
    ∀ᵇ u : Rows S, ∀ w : Cantor,
      (∃ᵇ c : Rows Sᶜ, w ∈ A ((rowSplit S).symm (u,c))) →
      ∀ᵇ c : Rows Sᶜ, w ∈ A ((rowSplit S).symm (u,c)) := by
  apply project_typical_head
  filter_upwards [hzero] with x hx w he
  have freq : ∃ᵇ y : ValueList, w ∈ A (mix S x y) := by
    intro no
    exact he ((cat_complement S (fun c => w ∉ A ((rowSplit S).symm (S.domRestrict x,c)))).mp
      (by simpa only [split_mix] using no))
  have h : w ∈ literal S A (residual (Rows Sᶜ)) (S.domRestrict x) := (cat_literal S A x) ▸ hx w freq
  exact h

end IU311MarkingCoordinates

#print axioms IU311MarkingCoordinates.subordinate_split_commutes
#print axioms IU311MarkingCoordinates.actual_typical_head_zero

namespace IU311MarkingCoordinates

section

variable {D : Type} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D] [PolishSpace D]
variable {S F : Set ℕ} (sub : S ⊆ F) (h : D ≃ₜ Rows S)

noncomputable def headChart : D × Rows (F \ S) ≃ₜ Rows F :=
  (h.prodCongr (Homeomorph.refl (Rows (F \ S)))).trans (markedSplit sub).symm

omit [MeasurableSpace D] [BorelSpace D] in
theorem chart_read {K : Rows F → Padded} {A : Family}
    (versions : ∀ᵇ v : Rows F, denote (K v) = literal F A (residual (Rows Fᶜ)) v) :
    ∀ᵇ d : D, ∀ᵇ p : Rows (F \ S), ∀ w : Cantor,
      w ∈ denote (K (headChart sub h (d,p))) ↔
        ∀ᵇ y : Rows Fᶜ, w ∈ A ((rowSplit F).symm (headChart sub h (d,p),y)) := by
  have lifted : ∀ᵇ x : D × Rows (F \ S),
      denote (K (headChart sub h x)) = literal F A (residual (Rows Fᶜ)) (headChart sub h x) :=
    residual_preimage_of_openQuotientMap (headChart sub h).isOpenQuotientMap versions
  filter_upwards [eventually_comeager_sections lifted] with d hd
  have localRead : ∀ᵇ p : Rows (F \ S),
      denote (K (headChart sub h (d,p))) =
        literal F A (residual (Rows Fᶜ)) (headChart sub h (d,p)) := hd
  filter_upwards [localRead] with p hp w
  rw [hp]
  rfl

omit [MeasurableSpace D] [BorelSpace D] [PolishSpace D] in
theorem flat_complement_frequent {A : Family} {d : D} {w : Cantor}
    (hv : ∃ᵇ p : Rows (F \ S) × Rows Fᶜ,
       w ∈ A ((rowSplit F).symm (headChart sub h (d,p.1),p.2))) :
    ∃ᵇ c : Rows Sᶜ, w ∈ A ((rowSplit S).symm (h d,c)) := by
  intro no
  apply hv
  have hf : ∀ᵇ p : Rows (F \ S) × Rows Fᶜ,
      w ∉ A ((rowSplit S).symm (h d,(complementarySplit sub).symm p)) :=
    residual_preimage_of_openQuotientMap (complementarySplit sub).symm.isOpenQuotientMap no
  apply hf.mono
  intro p hp
  change w ∉ A ((rowSplit F).symm ((markedSplit sub).symm (h d,p.1),p.2))
  rw [subordinate_split_commutes]
  exact hp

end

theorem actual_rows_polish (Q : Set ℕ) : PolishSpace (Rows Q) := by
  constructor

/-- The two independently chosen finite markings may live on different
actual flat charts and at different slots. The input h is the common
marked-coordinate homeomorphism, not a hypothesis about the lists. -/
theorem actual_two_markings_cross {S T F G : Set ℕ} (s : S ⊆ F) (t : T ⊆ G)
    (h : Rows S ≃ₜ Rows T)
    {L : ValueList → Padded} {R : ValueList → Padded}
    (K : Rows F → Padded) (N : Rows G → Padded)
    (mk : Measurable K) (mn : Measurable N)
    (rK : ∀ᵇ u : Rows F, denote (K u) = literal F (fun z => denote (L z)) (residual (Rows Fᶜ)) u)
    (rN : ∀ᵇ u : Rows G, denote (N u) = literal G (fun z => denote (R z)) (residual (Rows Gᶜ)) u)
    (zL : Zero (residual ValueList) (fun z => denote (L z)) S)
    (zR : Zero (residual ValueList) (fun z => denote (R z)) T) :
    ∀ᵇ p : (Rows S × Rows (F \ S)) × Rows (G \ T),
      denote (K (headChart s (Homeomorph.refl (Rows S)) p.1)) ∩
        denote (N (headChart t h (p.1.1,p.2))) ⊆
      literal S (fun z => denote (L z)) (residual (Rows Sᶜ)) p.1.1 ∩
        literal T (fun z => denote (R z)) (residual (Rows Tᶜ)) (h p.1.1) := by
  let pS : PolishSpace (Rows S) := actual_rows_polish S
  let pl : PolishSpace (Rows (F \ S)) := actual_rows_polish (F \ S)
  let pr : PolishSpace (Rows (G \ T)) := actual_rows_polish (G \ T)
  let pFc : PolishSpace (Rows Fᶜ) := actual_rows_polish Fᶜ
  let pGc : PolishSpace (Rows Gᶜ) := actual_rows_polish Gᶜ
  let A (v : Rows S × Rows (F \ S)) : Padded := K (headChart s (Homeomorph.refl (Rows S)) v)
  let B (v : Rows S × Rows (G \ T)) : Padded := N (headChart t h v)
  have mA : Measurable A := mk.comp (headChart s (Homeomorph.refl (Rows S))).continuous.measurable
  have mB : Measurable B := mn.comp (headChart t h).continuous.measurable
  have both := crossMarkings mA mB
  have r1 := chart_read s (Homeomorph.refl (Rows S)) rK
  have r2 := chart_read t h rN
  have lz := actual_typical_head_zero zL
  have rz : ∀ᵇ d : Rows S, ∀ w, (∃ᵇ c : Rows Tᶜ, w ∈ denote (R ((rowSplit T).symm (h d,c)))) →
      ∀ᵇ c : Rows Tᶜ, w ∈ denote (R ((rowSplit T).symm (h d,c))) :=
    residual_preimage_of_openQuotientMap h.isOpenQuotientMap (actual_typical_head_zero zR)
  have prio (U : Set (Rows S)) (hu : U ∈ residual (Rows S)) :
      ∀ᵇ p : (Rows S × Rows (F \ S)) × Rows (G \ T), p.1.1 ∈ U :=
    residual_preimage_of_openQuotientMap
      ((isOpenQuotientMap_fst : IsOpenQuotientMap (Prod.fst : Rows S × Rows (F \ S) → Rows S)).comp
        (isOpenQuotientMap_fst : IsOpenQuotientMap (Prod.fst :
          (Rows S × Rows (F \ S)) × Rows (G \ T) → Rows S × Rows (F \ S)))) hu
  filter_upwards [both, prio _ r1, prio _ r2, prio _ lz, prio _ rz] with p main h1 h2 zero1 zero2
  intro w em
  obtain ⟨left,right⟩ := main em
  exact ⟨zero1 w (flat_complement_frequent s (Homeomorph.refl (Rows S))
    (A := fun z => denote (L z)) (d := p.1.1) (w := w)
    (conditional_projects (T := fun x => L ((rowSplit F).symm (headChart s (Homeomorph.refl (Rows S)) x.1,x.2))) h1 left)),
    zero2 w (flat_complement_frequent t h
      (A := fun z => denote (R z)) (d := p.1.1) (w := w)
      (conditional_projects (T := fun x => R ((rowSplit G).symm (headChart t h x.1,x.2))) h2 right))⟩

end IU311MarkingCoordinates

#print axioms IU311MarkingCoordinates.chart_read
#print axioms IU311MarkingCoordinates.actual_two_markings_cross

namespace IU311MarkingCoordinates

open IU311Omit

/-- Actual two-chart category crossing, with both Borel marked lists and
their shared-section zero–one produced by the checked public §211 module.
The only relation on the charts is the actual shared-coordinate matching. -/
theorem actual_two_chart_markings {ι κ : Type} {n m : ℕ}
    (e : ℕ ≃ ι × ℕ) (a : ι → Set (Fin n)) (L : ListObservation n)
    (f : ℕ ≃ κ × ℕ) (b : κ → Set (Fin m)) (R : ListObservation m)
    (F G : Finset ℕ) {S T : Set ℕ} (s : S ⊆ (F : Set ℕ)) (t : T ⊆ (G : Set ℕ))
    (h : Rows S ≃ₜ Rows T) :
    ∃ (K : Rows (F : Set ℕ) → Padded) (N : Rows (G : Set ℕ) → Padded),
      Measurable K ∧ Measurable N ∧
      (∀ᵇ u : Rows (F : Set ℕ), denote (K u) =
        literal F (flatAnswers e a L) (residual (Rows ((F : Set ℕ)ᶜ))) u) ∧
      (∀ᵇ u : Rows (G : Set ℕ), denote (N u) =
        literal G (flatAnswers f b R) (residual (Rows ((G : Set ℕ)ᶜ))) u) ∧
      ∀ᵇ x : (Rows S × Rows ((F : Set ℕ) \ S)) × Rows ((G : Set ℕ) \ T),
        denote (K (headChart s (Homeomorph.refl (Rows S)) x.1)) ∩
          denote (N (headChart t h (x.1.1,x.2))) ⊆
        literal S (flatAnswers e a L) (residual (Rows Sᶜ)) x.1.1 ∩
          literal T (flatAnswers f b R) (residual (Rows Tᶜ)) (h x.1.1) := by
  obtain ⟨mK,mKreg,mKread,_⟩ := actual_head_versions e a (fun _ : PUnit => L)
  obtain ⟨mN,mNreg,mNread,_⟩ := actual_head_versions f b (fun _ : PUnit => R)
  refine ⟨mK PUnit.unit F,mN PUnit.unit G,mKreg _ _,mNreg _ _,mKread _ _,mNread _ _,?_⟩
  exact actual_two_markings_cross s t h (L := flatLift e a L) (R := flatLift f b R) _ _
    (mKreg _ _) (mNreg _ _) (mKread _ _) (mNread _ _)
    (cat_part_zero (IU311NativeList.infinite_partition e) (flatAnswers_listed e a L)
      (flatAnswers_invariant e a L) (F.finite_toSet.subset s))
    (cat_part_zero (IU311NativeList.infinite_partition f) (flatAnswers_listed f b R)
      (flatAnswers_invariant f b R) (G.finite_toSet.subset t))

end IU311MarkingCoordinates

#print axioms IU311MarkingCoordinates.actual_two_chart_markings

namespace IU311MarkingCoordinates

open IU311Omit

/-- The intrinsic version has no existential helper lists in its conclusion.
The same common coordinates actually survive in both literal sections. -/
theorem actual_two_chart_literal_crossing {ι κ : Type} {n m : ℕ}
    (e : ℕ ≃ ι × ℕ) (a : ι → Set (Fin n)) (L : ListObservation n)
    (f : ℕ ≃ κ × ℕ) (b : κ → Set (Fin m)) (R : ListObservation m)
    (F G : Finset ℕ) {S T : Set ℕ} (s : S ⊆ (F : Set ℕ)) (t : T ⊆ (G : Set ℕ))
    (h : Rows S ≃ₜ Rows T) :
    ∀ᵇ x : (Rows S × Rows ((F : Set ℕ) \ S)) × Rows ((G : Set ℕ) \ T),
      literal F (flatAnswers e a L) (residual (Rows ((F : Set ℕ)ᶜ)))
        (headChart s (Homeomorph.refl (Rows S)) x.1) ∩
      literal G (flatAnswers f b R) (residual (Rows ((G : Set ℕ)ᶜ)))
        (headChart t h (x.1.1,x.2)) ⊆
      literal S (flatAnswers e a L) (residual (Rows Sᶜ)) x.1.1 ∩
        literal T (flatAnswers f b R) (residual (Rows Tᶜ)) (h x.1.1) := by
  obtain ⟨K,N,_,_,rk,rn,cross⟩ := actual_two_chart_markings e a L f b R F G s t h
  let X := (Rows S × Rows ((F : Set ℕ) \ S)) × Rows ((G : Set ℕ) \ T)
  let left : X → Rows (F : Set ℕ) := headChart s (Homeomorph.refl (Rows S)) ∘ Prod.fst
  let right : X → Rows (G : Set ℕ) := headChart t h ∘ Prod.fst ∘ IU311NativeCross.swapPrivate
  have ql : IsOpenQuotientMap left := (headChart s (Homeomorph.refl (Rows S))).isOpenQuotientMap.comp
    isOpenQuotientMap_fst
  have qr : IsOpenQuotientMap right := (headChart t h).isOpenQuotientMap.comp
    (isOpenQuotientMap_fst.comp IU311NativeCross.swapPrivate.isOpenQuotientMap)
  have rl : ∀ᵇ x : X, denote (K (left x)) =
      literal F (flatAnswers e a L) (residual (Rows ((F : Set ℕ)ᶜ))) (left x) :=
    residual_preimage_of_openQuotientMap ql rk
  have rr : ∀ᵇ x : X, denote (N (right x)) =
      literal G (flatAnswers f b R) (residual (Rows ((G : Set ℕ)ᶜ))) (right x) :=
    residual_preimage_of_openQuotientMap qr rn
  filter_upwards [rl,rr,cross] with x hk hn c
  change literal F (flatAnswers e a L) (residual (Rows ((F : Set ℕ)ᶜ))) (left x) ∩
    literal G (flatAnswers f b R) (residual (Rows ((G : Set ℕ)ᶜ))) (right x) ⊆ _
  rw [← hk,← hn]
  exact c

/-- The full three-part list of coordinate values is read from one
finite tuple, with no additional coordinate besides those distinct marks. -/
noncomputable def finiteMarkedChart (S P Q : Set ℕ)
    [Finite S] [Finite P] [Finite Q] :
    (Fin (Nat.card ((S ⊕ P) ⊕ Q)) → Cantor) ≃ₜ (Rows S × Rows P) × Rows Q :=
  (Homeomorph.piCongrLeft (Y := fun _ : (S ⊕ P) ⊕ Q => Cantor) (Finite.equivFin _).symm).trans
    ((Homeomorph.sumPiEquivProdPi (S ⊕ P) Q (fun _ => Cantor)).trans
      ((Homeomorph.sumPiEquivProdPi S P (fun _ => Cantor)).prodCongr (Homeomorph.refl (Rows Q))))

theorem finite_marked_tuple_crossing {ι κ : Type} {n m : ℕ}
    (e : ℕ ≃ ι × ℕ) (a : ι → Set (Fin n)) (L : ListObservation n)
    (f : ℕ ≃ κ × ℕ) (b : κ → Set (Fin m)) (R : ListObservation m)
    (F G : Finset ℕ) {S T : Set ℕ} (s : S ⊆ (F : Set ℕ)) (t : T ⊆ (G : Set ℕ))
    (h : Rows S ≃ₜ Rows T) :
    let fs : Finite S := (F.finite_toSet.subset s).to_subtype
    let fp : Finite ↑((F : Set ℕ) \ S) :=
      (F.finite_toSet.subset (sdiff_subset : ((F : Set ℕ) \ S) ⊆ F)).to_subtype
    let fq : Finite ↑((G : Set ℕ) \ T) :=
      (G.finite_toSet.subset (sdiff_subset : ((G : Set ℕ) \ T) ⊆ G)).to_subtype
    ∀ᵇ v : Fin (Nat.card ((S ⊕ ↑((F : Set ℕ) \ S)) ⊕ ↑((G : Set ℕ) \ T))) → Cantor,
      let p := @finiteMarkedChart S ((F : Set ℕ) \ S) ((G : Set ℕ) \ T) fs fp fq v
      literal F (flatAnswers e a L) (residual (Rows ((F : Set ℕ)ᶜ)))
        (headChart s (Homeomorph.refl (Rows S)) p.1) ∩
      literal G (flatAnswers f b R) (residual (Rows ((G : Set ℕ)ᶜ)))
        (headChart t h (p.1.1,p.2)) ⊆
      literal S (flatAnswers e a L) (residual (Rows Sᶜ)) p.1.1 ∩
        literal T (flatAnswers f b R) (residual (Rows Tᶜ)) (h p.1.1) := by
  dsimp only
  let fs : Finite S := (F.finite_toSet.subset s).to_subtype
  let fp : Finite ↑((F : Set ℕ) \ S) :=
    (F.finite_toSet.subset (sdiff_subset : ((F : Set ℕ) \ S) ⊆ F)).to_subtype
  let fq : Finite ↑((G : Set ℕ) \ T) :=
    (G.finite_toSet.subset (sdiff_subset : ((G : Set ℕ) \ T) ⊆ G)).to_subtype
  exact residual_preimage_of_openQuotientMap
    (finiteMarkedChart S ((F : Set ℕ) \ S) ((G : Set ℕ) \ T)).isOpenQuotientMap
    (actual_two_chart_literal_crossing e a L f b R F G s t h)

end IU311MarkingCoordinates

#print axioms IU311MarkingCoordinates.actual_two_chart_literal_crossing
#print axioms IU311MarkingCoordinates.finite_marked_tuple_crossing
