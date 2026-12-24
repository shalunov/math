import IUPrintedLimitTransferLocationsStock
import IUPrintedLimitTransferTypedInterleavingStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 2900000
variable {b : Ordinal.{u}} {lam : Rank b} 
variable {H : Set (RawPlacementPresentation b)}

def transferLeast {Z : Type*} (P : Z→ℕ→Prop) (z : Z) : ℕ :=
  if h : ∃ n,P z n then Nat.find h else 0

theorem transferLeast_exact {Z : Type*} (P : Z→ℕ→Prop) (z : Z) (n : ℕ)
    (hP : ∀ m,P z m ↔ m=n) :
    transferLeast P z=n := by
  have h : ∃ m,P z m := ⟨n,(hP _).mpr rfl⟩
  rw [transferLeast,dite_eq_left h]
  exact (hP _).mp (Nat.find_spec h)

theorem transferLeast_measurable {Z : Type*} [MeasurableSpace Z] (P : Z→ℕ→Prop)
    (hP : ∀ n,MeasurableSet {z | P z n}) : Measurable (transferLeast P) := by
  apply measurable_to_nat
  intro z₀
  let n := transferLeast P z₀
  let M : Set Z := {z | P z n ∧ ∀ m : Fin n,¬P z m.1}
  let N : Set Z := {z | ¬∃ m,P z m}
  have hM : MeasurableSet M := by
    have hI : MeasurableSet (⋂ m : Fin n,{z | ¬P z m.1}) :=
      MeasurableSet.iInter (fun m=>(hP m.1).compl)
    exact (hP n).inter (hI.congr (by ext z; exact Set.mem_iInter))
  have hN : MeasurableSet N := (measurableSet_exists_countable_readout _ hP).compl
  have e : transferLeast P ⁻¹' {n} = M ∪ (if n=0 then N else ∅) := by
    ext z
    change transferLeast P z=n ↔ _ 
    by_cases h : ∃ m,P z m
    · rw [transferLeast,dite_eq_left h,Nat.find_eq_iff]
      have hn : z∉N := fun hn=>hn h
      have hn' : z∉(if n=0 then N else ∅) := by split <;> simp_all
      simp only [mem_union,hn',or_false,M,mem_ofPred_eq]
      exact and_congr Iff.rfl
        ⟨fun a m=>a m.1 m.2,fun a m hm=>a ⟨m,hm⟩⟩
    · have hn : z∉M := fun hz=>h ⟨n,hz.1⟩
      rw [transferLeast,dite_eq_right h]
      have hz : z∈N := h
      by_cases h₀ : n=0
      · simp [hn,hz,h₀]
      · have hh : 0≠n := Ne.symm h₀
        simp [hn,h₀,hh]
  rw [e]
  exact hM.union (by split <;> simp_all)

variable (schema : ℕ→ℕ→Option (Before lam))

def SourceUsesTypedPaths (H : Set (RawPlacementPresentation b)) : Prop :=
  ∀ x∈H,∀ i,∃ w : TransferTypedWord ℕ,∀ P,x lam i P=true ↔
    PlacementWord.asRecords (r:=lam) (w.type,transferTypedTerm schema w) P

def sourceTransferHeader (x : RawPlacementPresentation b) (i : ℕ) : ℕ :=
  transferLeast (fun z n=>z lam i (2*n,[])=true) x

def sourceTransferSlot (x : RawPlacementPresentation b) (i n : ℕ) : ℕ :=
  transferLeast (fun z j=>match schema (sourceTransferHeader (lam:=lam) z i) n with
    | none => j=0
    | some q => z lam i (2*n+1,[(q,j)])=true) x

def sourceTransferWord (x : RawPlacementPresentation b) (i : ℕ) : TransferTypedWord ℕ :=
  ⟨sourceTransferHeader (lam:=lam) x i,sourceTransferSlot schema x i⟩

omit schema in
theorem sourceTransferHeader_measurable (i : ℕ) :
    Measurable (fun x : RawPlacementPresentation b=>sourceTransferHeader (lam:=lam) x i) :=
  transferLeast_measurable _ (fun n=>raw_record_read_measurable measurable_id lam i (2*n,[]))

theorem sourceTransferSlot_measurable [Countable (Rank b)] (i n : ℕ) :
    Measurable (fun x : RawPlacementPresentation b=>sourceTransferSlot schema x i n) := by
  unfold sourceTransferSlot
  apply transferLeast_measurable
  intro j
  let tests (q : Option (Before lam)) : Set (RawPlacementPresentation b) :=
    {x | match q with
      | none=>j=0
      | some r=>x lam i (2*n+1,[(r,j)])=true}
  have eq : {x | (match schema (sourceTransferHeader (lam:=lam) x i) n with
      | none=>j=0
      | some q=>x lam i (2*n+1,[(q,j)])=true)} =
    ⋃ k : ℕ, {x | sourceTransferHeader (lam:=lam) x i=k} ∩ tests (schema k n) := by
    ext x
    simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq,tests]
    exact ⟨fun h=>⟨_,rfl,h⟩,fun ⟨k,hk,h⟩=>hk.symm ▸ h⟩
  rw [eq]
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.inter (measurableSet_eq_fun (sourceTransferHeader_measurable (lam:=lam) i) measurable_const)
  rcases h : schema k n with _|q
  · simp only [tests]
    exact MeasurableSet.const _
  · simpa only [tests,id_eq] using raw_record_read_measurable measurable_id lam i (2*n+1,[(q,j)])

theorem sourceTransferWord_exact {x : RawPlacementPresentation b} {i : ℕ} {w : TransferTypedWord ℕ}
    (h : ∀ P,x lam i P=true ↔ PlacementWord.asRecords (r:=lam) (w.type,transferTypedTerm schema w) P) :
    sourceTransferHeader (lam:=lam) x i=w.type ∧ ∀ n,
      transferTypedTerm schema (sourceTransferWord schema x i) n=transferTypedTerm schema w n := by
  have hHead : sourceTransferHeader (lam:=lam) x i=w.type := by
    unfold sourceTransferHeader
    apply transferLeast_exact
    intro m
    rw [h]
    change ((2*m=2*w.type ∧ ([] : List (PlacementReference lam))=[]) ∨
      ∃ k p,transferTypedTerm schema w k=some p ∧ 2*m=2*k+1 ∧ []=[p]) ↔ _
    constructor
    · rintro (⟨a,_⟩|⟨k,_,_,a,_⟩) <;> omega
    · rintro rfl
      exact Or.inl ⟨rfl,rfl⟩
  refine ⟨hHead,fun n=>?_⟩
  change ((schema (sourceTransferHeader (lam:=lam) x i) n).map
    (fun p=>(p,sourceTransferSlot schema x i n)))=_
  rw [hHead]
  cases eq : schema w.type n with
  | none=>simp only [transferTypedTerm,eq,Option.map_none]
  | some q=>
    have hSlot : sourceTransferSlot schema x i n=w.slots n := by
      unfold sourceTransferSlot
      apply transferLeast_exact
      intro j
      rw [hHead,eq]
      change x lam i (2*n+1,[(q,j)])=true ↔ _
      rw [h]
      change ((2*n+1=2*w.type ∧ [(q,j)]=[]) ∨
        ∃ k p,transferTypedTerm schema w k=some p ∧ 2*n+1=2*k+1 ∧ [(q,j)]=[p]) ↔ _
      constructor
      · rintro (⟨he,_⟩|⟨k,p,ht,hk,hp⟩)
        · omega
        · have hek : k=n := by omega
          subst k
          have hes : (q,j)=p := (List.cons.inj hp).1
          simpa only [←hes,transferTypedTerm,eq,Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and] using ht.symm
      · rintro rfl
        exact Or.inr ⟨n,(q,w.slots n),by simp only [transferTypedTerm,eq,Option.map_some],rfl,rfl⟩
    simp only [transferTypedTerm,eq,Option.map_some,hSlot]

theorem sourceTransferWord_reads (hMode : SourceUsesTypedPaths schema H)
    {x : RawPlacementPresentation b} (hx : x∈H) (i : ℕ) (P : PlacementRecord lam) :
    x lam i P=true ↔
      PlacementWord.asRecords (r:=lam)
        ((sourceTransferWord schema x i).type,transferTypedTerm schema (sourceTransferWord schema x i)) P := by
  obtain ⟨w,hw⟩ := hMode x hx i
  obtain ⟨hType,hTerm⟩ := sourceTransferWord_exact schema hw
  have he : ((sourceTransferWord schema x i).type,transferTypedTerm schema (sourceTransferWord schema x i)) =
      (w.type,transferTypedTerm schema w) := Prod.ext hType (funext hTerm)
  change x lam i P=true ↔ PlacementWord.asRecords _ P
  rw [he]
  exact hw P

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.sourceTransferWord_reads
