import IUMarkedFreezeShaniStock
import MarkedFinal

open Set Function Filter Topology
open scoped Topology

namespace InvariantsUniversality.MarkedFreeze

abbrev GridOf (A : Type*) := ℕ → ℕ → A
abbrev OffCells (k : ℕ) := {s : ℕ × ℕ // s.1 ≠ k}
abbrev PairInputs (k : ℕ) (A : Type*) := (OffCells k → A) × ((ℕ → A) × (ℕ → A))
abbrev Candidates := {p : ℕ × ℕ // p.1 ≠ p.2}
abbrev ChoiceBank := GridOf Candidates

def splitCells (k : ℕ) (A : Type*) [TopologicalSpace A] :
    GridOf A ≃ₜ (OffCells k → A) × (ℕ → A) where
  toEquiv :=
    { toFun := fun x => (fun s => x s.val.1 s.val.2, x k)
      invFun := fun q j d => if h : j = k then q.2 d else q.1 ⟨(j,d),h⟩
      left_inv := by
        intro x
        funext j d
        by_cases hj : j = k <;> simp [hj]
      right_inv := by
        intro q
        apply Prod.ext
        · funext s
          simp only [dite_eq_right s.property]
        · funext d
          simp }
  continuous_toFun :=
    (continuous_pi fun s => (continuous_apply s.val.2).comp (continuous_apply s.val.1)).prodMk
      (continuous_apply k)
  continuous_invFun := by
    apply continuous_pi
    intro j
    apply continuous_pi
    intro d
    by_cases hj : j = k
    · simpa only [dite_eq_left hj, Function.comp_def] using (continuous_apply d).comp
        (continuous_snd : Continuous (Prod.snd : (OffCells k → A) × (ℕ → A) → (ℕ → A)))
    · simpa only [dite_eq_right hj, Function.comp_def] using (continuous_apply (⟨(j,d),hj⟩ : OffCells k)).comp
        (continuous_fst : Continuous (Prod.fst : (OffCells k → A) × (ℕ → A) → (OffCells k → A)))

def fullChoice {A : Type*} [TopologicalSpace A] (k : ℕ) (side : Bool)
    (p : PairInputs k A) : GridOf A :=
  (splitCells k A).symm (p.1, if side then p.2.2 else p.2.1)

theorem continuous_fullChoice {A : Type*} [TopologicalSpace A] (k : ℕ) (b : Bool) :
    Continuous (fullChoice (A := A) k b) := by
  cases b
  · exact (splitCells k A).symm.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  · exact (splitCells k A).symm.continuous.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))

theorem isOpenMap_fullChoice {A : Type*} [TopologicalSpace A] [Nonempty A] (k : ℕ) (b : Bool) :
    IsOpenMap (fullChoice (A := A) k b) := by
  cases b
  · exact (splitCells k A).symm.isOpenMap.comp ((Homeomorph.refl (OffCells k → A)).isOpenMap.prodMap isOpenMap_fst)
  · exact (splitCells k A).symm.isOpenMap.comp ((Homeomorph.refl (OffCells k → A)).isOpenMap.prodMap isOpenMap_snd)

theorem fullChoice_eq_off {A : Type*} [TopologicalSpace A] (k j : ℕ) (hj : j ≠ k)
    (p : PairInputs k A) : fullChoice k false p j = fullChoice k true p j := by
  funext d
  change (if h : j = k then p.2.1 d else p.1 ⟨(j,d),h⟩) =
    (if h : j = k then p.2.2 d else p.1 ⟨(j,d),h⟩)
  simp only [dite_eq_right hj]

def selected (p : Candidates) (b : Bool) : ℕ := if b then p.val.2 else p.val.1

theorem selected_surj : Surjective (fun p : Candidates × Bool => selected p.1 p.2) := by
  intro u
  exact ⟨(⟨(u,u+1), by change u ≠ u+1; omega⟩,false),rfl⟩

theorem selectedPair_surj :
    Surjective (fun p : Candidates × (Bool × Bool) =>
      (selected p.1 p.2.1, selected p.1 p.2.2)) := by
  rintro ⟨u,v⟩
  by_cases h : u = v
  · subst v
    exact ⟨(⟨(u,u+1), by change u ≠ u+1; omega⟩,false,false),rfl⟩
  · exact ⟨(⟨(u,v),h⟩,false,true),rfl⟩

def joinPi (I A B : Type*) [TopologicalSpace A] [TopologicalSpace B] :
    ((I → A) × (I → B)) ≃ₜ (I → A × B) where
  toEquiv := ⟨fun p i => (p.1 i,p.2 i), fun p => (fun i => (p i).1,fun i => (p i).2),
    fun _ => rfl, fun _ => rfl⟩
  continuous_toFun := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
  continuous_invFun := (continuous_pi fun i => continuous_fst.comp (continuous_apply i)).prodMk
    (continuous_pi fun i => continuous_snd.comp (continuous_apply i))

def offRead {I : Type*} (p : (I → Candidates) × (I → Bool)) : I → ℕ :=
  fun i => selected (p.1 i) (p.2 i)

def pairRead (p : (ℕ → Candidates) × ((ℕ → Bool) × (ℕ → Bool))) :
    (ℕ → ℕ) × (ℕ → ℕ) :=
  (fun d => selected (p.1 d) (p.2.1 d), fun d => selected (p.1 d) (p.2.2 d))

theorem offRead_continuous (I : Type*) : Continuous (offRead (I := I)) := by
  let f : Candidates × Bool → ℕ := fun p => selected p.1 p.2
  exact (continuous_pi fun i => (continuous_of_discreteTopology (f := f)).comp
    (continuous_apply i)).comp (joinPi I Candidates Bool).continuous

theorem offRead_open (I : Type*) : IsOpenMap (offRead (I := I)) := by
  let f : Candidates × Bool → ℕ := fun p => selected p.1 p.2
  have h : IsOpenMap f := fun _ _ => isOpen_discrete _
  exact (IsOpenMap.piMap (fun _ : I => h) (Eventually.of_forall fun _ => selected_surj)).comp (joinPi I Candidates Bool).isOpenMap

theorem offRead_surj (I : Type*) : Surjective (offRead (I := I)) := by
  intro a
  choose p hp using fun i => selected_surj (a i)
  exact ⟨(joinPi I Candidates Bool).symm p, funext hp⟩

theorem pairRead_properties : Continuous pairRead ∧ IsOpenMap pairRead := by
  let E := (Homeomorph.prodCongr (Homeomorph.refl (ℕ → Candidates)) (joinPi ℕ Bool Bool)).trans
    (joinPi ℕ Candidates (Bool × Bool))
  let f : Candidates × (Bool × Bool) → ℕ × ℕ := fun p =>
    (selected p.1 p.2.1, selected p.1 p.2.2)
  have h : IsOpenMap f := fun _ _ => isOpen_discrete _
  exact ⟨(joinPi ℕ ℕ ℕ).symm.continuous.comp
    ((continuous_pi fun i => (continuous_of_discreteTopology (f := f)).comp
      (continuous_apply i)).comp E.continuous),
    (joinPi ℕ ℕ ℕ).symm.isOpenMap.comp
      ((IsOpenMap.piMap (fun _ : ℕ => h) (Eventually.of_forall fun _ => selectedPair_surj)).comp E.isOpenMap)⟩

theorem pairRead_surj : Surjective pairRead := by
  intro a
  choose p hp using fun i => selectedPair_surj (a.1 i,a.2 i)
  refine ⟨(fun i => (p i).1,fun i => (p i).2.1,fun i => (p i).2.2), ?_⟩
  exact Prod.ext (funext fun i => congrArg Prod.fst (hp i)) (funext fun i => congrArg Prod.snd (hp i))

def indexRead (k : ℕ) (q : ChoiceBank × PairInputs k Bool) : PairInputs k ℕ :=
  ((offRead ((splitCells k Candidates q.1).1,q.2.1)),
    pairRead ((splitCells k Candidates q.1).2,q.2.2))

theorem continuous_indexRead (k : ℕ) : Continuous (indexRead k) :=
  ((offRead_continuous _).prodMap pairRead_properties.1).comp
    ((Homeomorph.prodProdProdComm _ _ _ _).continuous.comp
      ((splitCells k Candidates).prodCongr (Homeomorph.refl (PairInputs k Bool))).continuous)

theorem isOpenMap_indexRead (k : ℕ) : IsOpenMap (indexRead k) :=
  ((offRead_open _).prodMap pairRead_properties.2).comp
    ((Homeomorph.prodProdProdComm _ _ _ _).isOpenMap.comp
      ((splitCells k Candidates).prodCongr (Homeomorph.refl (PairInputs k Bool))).isOpenMap)

theorem surjective_indexRead (k : ℕ) : Surjective (indexRead k) :=
  ((offRead_surj _).prodMap pairRead_surj).comp
    ((Homeomorph.prodProdProdComm _ _ _ _).surjective.comp
      ((splitCells k Candidates).prodCongr (Homeomorph.refl (PairInputs k Bool))).surjective)

theorem indexRead_full (k : ℕ) (b : Bool) (q : ChoiceBank) (p : PairInputs k Bool) :
    fullChoice k b (indexRead k (q,p)) = fun i d => selected (q i d) (fullChoice k b p i d) := by
  funext i d
  cases b <;> by_cases h : i = k <;>
    simp [fullChoice, splitCells, indexRead, pairRead, offRead, h]

#print axioms isOpenMap_indexRead
#print axioms surjective_indexRead
#print axioms indexRead_full
end InvariantsUniversality.MarkedFreeze
