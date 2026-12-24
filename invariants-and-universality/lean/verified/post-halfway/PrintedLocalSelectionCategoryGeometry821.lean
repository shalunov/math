import PrintedRawComparisons842Aggregate

open Set Function Filter MeasureTheory Topology TopologicalSpace
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.LocalSelection
noncomputable section

theorem tapePrefix_isPrefix (r : Tape) {m n : ℕ} (h : m≤n) :
    (tapePrefix r m).IsPrefix (tapePrefix r n) := by
  induction n with
  | zero =>
    have e : m=0 := by omega
    subst m
    exact ⟨[],by simp⟩
  | succ n ih =>
    by_cases e : m=n+1
    · subst m
      exact ⟨[],by simp⟩
    · exact (ih (by omega)).trans ⟨[r n],(prefix_succ r n).symm⟩

theorem tail_prefix_forces_cylinder {p q : Word} (h : p.IsPrefix q) :
    rawCylinder q⊆rawCylinder p := by
  intro x hx
  have e : tapePrefix x q.length=q := hx
  have eq := h.trans (show q.IsPrefix (tapePrefix x q.length) from ⟨[],by simpa using e.symm⟩)
  have le : p.length≤q.length := h.length_le
  have e' := tapePrefix_isPrefix x le
  have a := List.prefix_iff_eq_take.mp e'
  rw [prefix_length] at a
  exact a.trans (List.prefix_iff_eq_take.mp eq).symm

theorem prefix_self_in_rawCylinder (x : Tape) (n : ℕ) : x∈rawCylinder (tapePrefix x n) := by
  change tapePrefix x (tapePrefix x n).length=tapePrefix x n
  rw [prefix_length]

theorem rawCylinder_at' (x : Tape) (n : ℕ) : rawCylinder (tapePrefix x n)=PiNat.cylinder x n := by
  ext r
  rw [rawCylinder_eq]
  simp only [mem_iInter,mem_ofPred_eq]
  constructor
  · intro h
    refine PiNat.mem_cylinder_iff.mpr (fun k hk=>?_ )
    have b := h ⟨k,by simpa only [prefix_length] using hk⟩
    simpa only [tapePrefix,List.getElem_ofFn] using b
  · intro h i
    have b := PiNat.mem_cylinder_iff.mp h i.val (by simpa only [prefix_length] using i.isLt)
    simpa only [tapePrefix,List.getElem_ofFn] using b

def NonemptyWord := {w : Word // 0<w.length}

def oneFalseBlock : NonemptyWord := ⟨[false],by simp⟩

theorem rawCylinders_nonempty (p : Word) : (rawCylinder p).Nonempty := by
  let r : Tape := fun n=>p[n]?.getD false
  refine ⟨r,?_⟩
  rw [rawCylinder_eq]
  exact mem_iInter.mpr (fun i=>by simp [r])

theorem rawExtension_covers_open (p : Word) (O : Set Tape) (hO : IsOpen O)
    (x : Tape) (hx : x∈O∩rawCylinder p) :
    ∃ w : NonemptyWord,rawCylinder (p++w.val)⊆O := by
  obtain ⟨n,hn,sub⟩ := InvariantsUniversality.JPCube.exists_prefix hO hx.1 (p.length+1)
  have e : p=tapePrefix x p.length := hx.2.symm
  obtain ⟨w,hw⟩ := (show p.IsPrefix (tapePrefix x n) from e.symm ▸ tapePrefix_isPrefix x (by omega))
  have wp : 0<w.length := by
    have z := congrArg List.length hw
    simp only [prefix_length,List.length_append] at z
    omega
  refine ⟨⟨w,wp⟩,?_⟩
  change rawCylinder (p++w)⊆O
  rw [hw,rawCylinder_at']
  exact sub

theorem rawCylinder_open' (p : Word) : IsOpen (rawCylinder p) := by
  rw [rawCylinder_eq]
  exact isOpen_iInter_of_finite fun i=>by
    change IsOpen ((fun x : Tape=>x i.val) ⁻¹' ({p[i.val]} : Set Bool))
    exact (isOpen_discrete _).preimage (continuous_apply i.val : Continuous (fun x : Tape=>x i.val))

structure CategoryPrefixSystem (σ J : Type*) where
  word : σ→Word
  next : σ→J→ℕ→σ
  grows : ∀ s j i,(word s).length<(word (next s j i)).length
  opens : ∀ s j O,IsOpen O→(O∩rawCylinder (word s)).Nonempty→
    ∃ i,rawCylinder (word (next s j i))⊆O

def CategoryPrefixSystem.guard {σ J : Type*} (C : CategoryPrefixSystem σ J) (s : σ) (j : J) : Set Tape :=
  (rawCylinder (C.word s))ᶜ ∪ ⋃ i,rawCylinder (C.word (C.next s j i))

theorem CategoryPrefixSystem.guard_open {σ J : Type*} (C : CategoryPrefixSystem σ J) (s : σ) (j : J) :
    IsOpen (C.guard s j) :=
  (rawCylinder_closed _).isOpen_compl.union (isOpen_iUnion fun _=>rawCylinder_open' _)

theorem CategoryPrefixSystem.guard_dense {σ J : Type*} (C : CategoryPrefixSystem σ J) (s : σ) (j : J) :
    Dense (C.guard s j) := by
  apply dense_iff_inter_open.mpr
  intro O ho hne
  by_cases h : O⊆rawCylinder (C.word s)
  · obtain ⟨i,hi⟩ := C.opens s j O ho ⟨hne.choose,hne.choose_spec,h hne.choose_spec⟩
    obtain ⟨x,hx⟩ := rawCylinders_nonempty (C.word (C.next s j i))
    exact ⟨x,hi hx,Or.inr (mem_iUnion.mpr ⟨i,hx⟩)⟩
  · simp only [subset_def,not_forall] at h
    obtain ⟨x,hx,hnot⟩ := h
    exact ⟨x,hx,Or.inl hnot⟩

def CategoryPrefixSystem.generic {σ J : Type*} (C : CategoryPrefixSystem σ J) : Set Tape :=
  ⋂ (s : σ) (j : J),C.guard s j

theorem CategoryPrefixSystem.generic_residual {σ J : Type*} [Countable σ] [Countable J]
    (C : CategoryPrefixSystem σ J) : C.generic∈residual Tape := by
  apply (countable_iInter_mem).mpr
  intro s
  exact countable_iInter_mem.mpr fun j=>residual_of_dense_open (C.guard_open s j) (C.guard_dense s j)

theorem CategoryPrefixSystem.generic_measurable {σ J : Type*} [Countable σ] [Countable J]
    (C : CategoryPrefixSystem σ J) : MeasurableSet C.generic :=
  MeasurableSet.iInter fun s=>MeasurableSet.iInter fun j=>(C.guard_open s j).measurableSet

theorem CategoryPrefixSystem.generic_step {σ J : Type*} (C : CategoryPrefixSystem σ J)
    {x : Tape} (h : x∈C.generic) {s : σ} (hs : x∈rawCylinder (C.word s)) (j : J) :
    ∃ i,x∈rawCylinder (C.word (C.next s j i)) := by
  have hx := mem_iInter.mp (mem_iInter.mp h s) j
  rcases hx with hn|hn
  · exact (hn hs).elim
  · exact mem_iUnion.mp hn

def firstIndex (P : Tape→ℕ→Prop) (x : Tape) : ℕ := by
  classical
  exact if h : ∃ i,P x i then Nat.find h else 0

theorem firstIndex_spec (P : Tape→ℕ→Prop) (x : Tape) (h : ∃ i,P x i) :
    P x (firstIndex P x) := by
  classical
  rw [firstIndex,dite_eq_left h]
  exact Nat.find_spec h

theorem firstIndex_measurable (P : Tape→ℕ→Prop) (hp : ∀ i,MeasurableSet {x | P x i}) :
    Measurable (firstIndex P) := by
  classical
  let U : Set Tape := ⋃ i,{x | P x i}
  have um : MeasurableSet U := MeasurableSet.iUnion hp
  have m (i : ℕ) : MeasurableSet {x | P x i ∨ x∉U ∧ i=0} := by
    by_cases e : i=0
    · convert (hp i).union um.compl using 1
      ext x
      change (P x i ∨ x∉U ∧ i=0) ↔ P x i ∨ x∉U
      simp [e]
    · simpa [e] using hp i
  have total (x : Tape) : ∃ i,P x i ∨ x∉U ∧ i=0 := by
    by_cases h : x∈U
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨i,Or.inl hi⟩
    · exact ⟨0,Or.inr ⟨h,rfl⟩⟩
  have e : firstIndex P=(fun x=>Nat.find (total x)) := by
    funext x
    by_cases h : ∃ i,P x i
    · have hu : x∈U := mem_iUnion.mpr h
      have ee (i : ℕ) : (P x i ∨ x∉U ∧ i=0)↔P x i := by simp [hu]
      rw [firstIndex,dite_eq_left h]
      apply le_antisymm
      · exact Nat.find_min' h ((ee _).mp (Nat.find_spec (total x)))
      · exact Nat.find_min' (total x) ((ee _).mpr (Nat.find_spec h))
    · rw [firstIndex,dite_eq_right h]
      exact (Nat.le_zero.mp (Nat.find_min' (total x) (Or.inr ⟨fun hu=>h (mem_iUnion.mp hu),rfl⟩))).symm
  rw [e]
  exact measurable_find total m

#print axioms CategoryPrefixSystem.generic_residual
#print axioms rawExtension_covers_open
#print axioms firstIndex_measurable
end
end InvariantsUniversality.Chapter8.LocalSelection
