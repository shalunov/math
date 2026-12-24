import IUAnalyticBairePullback
import IUMarkedExhaustionRKDegreeStock

namespace InvariantsUniversality.MarkedFreeze.PolishOrbitObstruction
open Set Filter Function Topology TopologicalSpace MeasureTheory
open Chapter4.AnalyticBaire
open scoped Classical Topology
noncomputable section
universe u v

/-- Borel pullback of analytic sets, without asserting Baire regularity
of preimages of arbitrary sets with the Baire property. -/
theorem analytic_preimage_measurable
    {X : Type u} {Y : Type v} [t : TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {S : Set Y} (hS : AnalyticSet S)
    {g : X→Y} (mg : Measurable g) : AnalyticSet (g ⁻¹' S) := by
  obtain ⟨t',ht',hg,hp⟩ := mg.exists_continuous
  have hpre : @AnalyticSet X t' (g ⁻¹' S) := @AnalyticSet.preimage X Y t' _ hp _ S hS g hg
  have h := @AnalyticSet.image_of_continuous X t' X t _ hpre id (continuous_id_of_le ht')
  rwa [image_id] at h

def wordPossible {Y : Type v} (f : (ℕ→ℕ)→Y) (p : PrefixWord) : Set Y :=
  f '' wordCylinder p

theorem wordPossible_first {Y : Type v} (f : (ℕ→ℕ)→Y) :
    wordPossible f firstWord = range f := by rw [wordPossible,wordCylinder_first,image_univ]

theorem wordPossible_children {Y : Type v} (f : (ℕ→ℕ)→Y) (p : PrefixWord) :
    wordPossible f p = ⋃ d : ℕ,wordPossible f (appendDigit p d) := by
  unfold wordPossible
  rw [wordCylinder_children,image_iUnion]

theorem wordCylinder_open (p : PrefixWord) : IsOpen (wordCylinder p) := by
  let x : ℕ→ℕ := fun i=>if h : i<p.1 then p.2 ⟨i,h⟩ else 0
  have e : wordCylinder p=PiNat.cylinder x p.1 := by
    ext y
    constructor
    · intro h i hi
      simpa [x,hi] using h ⟨i,hi⟩
    · intro h i
      simpa [x,i.isLt] using h i.val i.isLt
  rw [e]
  exact PiNat.isOpen_cylinder _ _ _

theorem wordPossible_analytic {Y : Type v} [TopologicalSpace Y]
    {f : (ℕ→ℕ)→Y} (hf : Continuous f) (p : PrefixWord) : AnalyticSet (wordPossible f p) :=
  (wordCylinder_open p).analyticSet_image hf

def nextDigit {Y : Type v} (f : (ℕ→ℕ)→Y) (y : Y) (p : PrefixWord) : ℕ :=
  if h : ∃ d : ℕ,y∈wordPossible f (appendDigit p d) then Nat.find h else 0

theorem nextDigit_valid {Y : Type v} (f : (ℕ→ℕ)→Y) {y : Y} {p : PrefixWord}
    (h : y∈wordPossible f p) : y∈wordPossible f (appendDigit p (nextDigit f y p)) := by
  have he := mem_iUnion.mp (wordPossible_children f p ▸ h)
  unfold nextDigit
  rw [dite_eq_left he]
  exact Nat.find_spec he

def firstBranch {Y : Type v} (f : (ℕ→ℕ)→Y) (y : Y) :
    (n : ℕ)→Fin n→ℕ
  | 0 => Fin.elim0
  | n+1 =>
    let p := firstBranch f y n
    Fin.snoc p (nextDigit f y ⟨n,p⟩)

def firstRead {Y : Type v} (f : (ℕ→ℕ)→Y) (y : Y) (n : ℕ) : ℕ :=
  firstBranch f y (n+1) (Fin.last n)

theorem firstBranch_valid {Y : Type v} (f : (ℕ→ℕ)→Y) {y : Y} (h : y∈range f) :
    ∀ n : ℕ,y∈wordPossible f ⟨n,firstBranch f y n⟩ := by
  intro n
  induction n with
  | zero => exact (wordPossible_first f).symm ▸ h
  | succ n ih => exact nextDigit_valid f ih

theorem firstBranch_coherent {Y : Type v} (f : (ℕ→ℕ)→Y) (y : Y) :
    ∀ (n : ℕ) (i : Fin n),firstBranch f y n i=firstRead f y i.val := by
  intro n
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i
    refine Fin.lastCases rfl (fun j=>?_) i
    simpa only [firstBranch,Fin.snoc_castSucc,Fin.val_castSucc] using ih j

theorem firstRead_correct {Y : Type v} [TopologicalSpace Y] [T2Space Y]
    {f : (ℕ→ℕ)→Y} (hf : Continuous f) {y : Y} (hy : y∈range f) :
    f (firstRead f y)=y := by
  apply Eq.symm
  apply continuous_prefix_closures_determine hf
  intro n
  have e := funext (firstBranch_coherent f y n)
  rw [←e]
  exact subset_closure (firstBranch_valid f hy n)

private theorem nextDigit_spec {Y : Type v} (f : (ℕ→ℕ)→Y) (y : Y) (p : PrefixWord) (k : ℕ) :
    nextDigit f y p=k ↔
      (y∈wordPossible f (appendDigit p k) ∧
        ∀ d : Fin k,y∉wordPossible f (appendDigit p d.val)) ∨
        (k=0 ∧ ∀ d : ℕ,y∉wordPossible f (appendDigit p d)) := by
  unfold nextDigit
  by_cases he : ∃ d : ℕ,y∈wordPossible f (appendDigit p d)
  · rw [dite_eq_left he]
    constructor
    · rintro rfl
      exact Or.inl ⟨Nat.find_spec he,fun d=>Nat.find_min he d.isLt⟩
    · rintro (⟨hk,hm⟩|⟨_,he'⟩)
      · apply le_antisymm (Nat.find_min' he hk)
        by_contra! h
        exact hm ⟨_,h⟩ (Nat.find_spec he)
      · obtain ⟨d,hd⟩ := he
        exact (he' d hd).elim
  · rw [dite_eq_right he]
    exact ⟨fun h=>Or.inr ⟨h.symm,fun d hd=>he ⟨d,hd⟩⟩,
      fun h=>h.elim (fun h=>(he ⟨k,h.1⟩).elim) (fun h=>h.1.symm)⟩

section Pullback
variable {X : Type u} {Y : Type v} [TopologicalSpace X]
variable (f : (ℕ→ℕ)→Y) (g : X→Y)
variable (h : ∀ p,BaireMeasurableSet (g ⁻¹' wordPossible f p))
include h

omit h in
private theorem baire_forall {J : Type*} [Countable J] (P : X→J→Prop)
    (hP : ∀ j,BaireMeasurableSet {x | P x j}) : BaireMeasurableSet {x | ∀ j,P x j} := by
  have e : {x | ∀ j,P x j} = ⋂ j,{x | P x j} := by ext x; simp only [mem_ofPred_eq,mem_iInter]
  rw [e]
  exact BaireMeasurableSet.iInter hP

omit h in
private theorem baire_and (P Q : X→Prop) (hP : BaireMeasurableSet {x | P x})
    (hQ : BaireMeasurableSet {x | Q x}) : BaireMeasurableSet {x | P x ∧ Q x} := hP.inter hQ

omit h in
private theorem baire_or (P Q : X→Prop) (hP : BaireMeasurableSet {x | P x})
    (hQ : BaireMeasurableSet {x | Q x}) : BaireMeasurableSet {x | P x ∨ Q x} := hP.union hQ

omit h in
private theorem baire_const (P : Prop) : BaireMeasurableSet {_x : X | P} := by
  by_cases h : P
  · convert (isOpen_univ : IsOpen (univ : Set X)).baireMeasurableSet using 1
    ext x
    exact ⟨fun _=>trivial,fun _=>h⟩
  · convert (isOpen_empty : IsOpen (∅ : Set X)).baireMeasurableSet using 1
    ext x
    exact ⟨fun hx=>h hx,fun hx=>hx.elim⟩

theorem nextDigit_baire (p : PrefixWord) (k : ℕ) :
    BaireMeasurableSet {x : X | nextDigit f (g x) p=k} := by
  let P (x : X) (d : ℕ) := g x∈wordPossible f (appendDigit p d)
  have mP (d : ℕ) : BaireMeasurableSet {x | P x d} := h (appendDigit p d)
  have e : {x : X | nextDigit f (g x) p=k} =
      {x : X | (P x k ∧ ∀ d : Fin k,¬P x d.val) ∨ (k=0 ∧ ∀ d : ℕ,¬P x d)} :=
    Set.ext (fun x=>nextDigit_spec f (g x) p k)
  rw [e]
  apply baire_or
  · exact baire_and _ _ (mP k) (baire_forall (fun x (d : Fin k)=>¬P x d.val) (fun d=>(mP d.val).compl))
  · exact baire_and _ _ (baire_const (X:=X) (k=0))
      (baire_forall (fun x (d : ℕ)=>¬P x d) (fun d=>(mP d).compl))

omit h in
private theorem branch_snoc {n : ℕ} (p : Fin n→ℕ) (d : ℕ) (v : Fin (n+1)→ℕ) :
    Fin.snoc p d=v ↔ p=(fun i=>v i.castSucc) ∧ d=v (Fin.last n) := by
  constructor
  · intro h
    exact ⟨funext fun i=>by simpa using congrFun h i.castSucc,
      by simpa using congrFun h (Fin.last n)⟩
  · rintro ⟨h1,h2⟩
    subst p
    subst d
    funext i
    exact Fin.lastCases (by simp) (fun j=>by simp) i

theorem firstBranch_baire (n : ℕ) (p : Fin n→ℕ) :
    BaireMeasurableSet {x : X | firstBranch f (g x) n=p} := by
  induction n with
  | zero =>
    have he : {x : X | firstBranch f (g x) 0=p}=univ := by
      ext x
      exact ⟨fun _=>trivial,fun _=>funext fun i=>Fin.elim0 i⟩
    rw [he]
    exact isOpen_univ.baireMeasurableSet
  | succ n ih =>
    let q : Fin n→ℕ := fun i=>p i.castSucc
    have he : {x : X | firstBranch f (g x) (n+1)=p} =
        {x : X | firstBranch f (g x) n=q} ∩
          {x : X | nextDigit f (g x) ⟨n,q⟩=p (Fin.last n)} := by
      ext x
      change Fin.snoc (firstBranch f (g x) n)
        (nextDigit f (g x) ⟨n,firstBranch f (g x) n⟩)=p ↔ _
      rw [branch_snoc]
      change (firstBranch f (g x) n=q ∧
        nextDigit f (g x) ⟨n,firstBranch f (g x) n⟩=p (Fin.last n)) ↔ _
      constructor
      · rintro ⟨h₁,h₂⟩
        refine ⟨h₁,?_⟩
        change nextDigit f (g x) ⟨n,q⟩=p (Fin.last n)
        rwa [←h₁]
      · rintro ⟨h₁,h₂⟩
        refine ⟨h₁,?_⟩
        rwa [h₁]
    rw [he]
    exact (ih q).inter (nextDigit_baire f g h ⟨n,q⟩ (p (Fin.last n)))

theorem firstRead_baire_open {U : Set (ℕ→ℕ)} (oU : IsOpen U) :
    BaireMeasurableSet {x : X | firstRead f (g x) ∈ U} := by
  let P := {p : PrefixWord | wordCylinder p⊆U}
  have he : {x : X | firstRead f (g x) ∈ U} =
      ⋃ p : P,{x : X | firstBranch f (g x) p.val.1=p.val.2} := by
    ext x
    constructor
    · intro hx
      let w := firstRead f (g x)
      obtain ⟨W,⟨y,n,rfl⟩,hW,hSub⟩ :=
        (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ=>ℕ)).exists_subset_of_mem_open hx oU
      let p : P := ⟨⟨n,fun i=>w i⟩,fun z hz=>hSub fun i hi=>
        (hz ⟨i,hi⟩).trans (hW i hi)⟩
      exact mem_iUnion.mpr ⟨p,funext (firstBranch_coherent f (g x) n)⟩
    · intro hx
      obtain ⟨p,hp⟩ := mem_iUnion.mp hx
      apply p.property
      intro i
      exact ((firstBranch_coherent f (g x) p.val.1 i).symm.trans (congrFun hp i))
  rw [he]
  exact BaireMeasurableSet.iUnion fun p=>firstBranch_baire f g h p.val.1 p.val.2
end Pullback

theorem firstRead_baire_borel_pullback
    {X : Type u} {Y : Type v} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : (ℕ→ℕ)→Y} (hf : Continuous f)
    {g : X→Y} (mg : Measurable g) {U : Set (ℕ→ℕ)} (oU : IsOpen U) :
    BaireMeasurableSet {x : X | firstRead f (g x) ∈ U} :=
  firstRead_baire_open f g (fun p=>analytic_baire (analytic_preimage_measurable (wordPossible_analytic hf p) mg)) oU

end
end InvariantsUniversality.MarkedFreeze.PolishOrbitObstruction

#print axioms InvariantsUniversality.MarkedFreeze.PolishOrbitObstruction.firstRead_correct
#print axioms InvariantsUniversality.MarkedFreeze.PolishOrbitObstruction.firstRead_baire_borel_pullback
