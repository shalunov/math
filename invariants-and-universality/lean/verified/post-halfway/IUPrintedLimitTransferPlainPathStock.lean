import IUPrintedLimitTransferSourcePathReadoutStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {b : Ordinal.{u}} {c : Ordinal.{v}} {lam : Rank b} {S : Set (Rank b)}
variable {H : Set (RawPlacementPresentation b)}
variable (hS : TransferCofinal S lam) (e : S ≃o Rank c) (hLam : lam∈S)
variable (schema : ℕ→ℕ→Option (Before lam)) (rep : Before lam→ℕ→ℕ)

def transportTransferSchema (k n : ℕ) : Option (Before (e ⟨lam,hLam⟩)) :=
  (schema k n).map (transferLocation hS e hLam)

def transportTransferWord (w : TransferTypedWord ℕ) : TransferTypedWord ℕ :=
  ⟨w.type,fun n=>match schema w.type n with
      | none=>0
      | some q=>rep q (w.slots n)⟩

theorem transportTransferTerm (w : TransferTypedWord ℕ) (n : ℕ) :
    transferTypedTerm (transportTransferSchema hS e hLam schema)
      (transportTransferWord schema rep w) n =
    (transferTypedTerm schema w n).map (fun q=>(transferLocation hS e hLam q.1,rep q.1 q.2)) := by
  unfold transferTypedTerm transportTransferWord transportTransferSchema
  cases E : schema w.type n <;> simp only [E,Option.map_none,Option.map_some]

theorem transportTransferWord_compare (w z : TransferTypedWord ℕ)
    (x y : RawPlacementPresentation b) (X Y : RawPlacementPresentation c)
    (hSlot : ∀ q i j,
      placementLetterEq X Y (transferLocation hS e hLam q).1 (rep q i) (rep q j) ↔
      placementLetterEq x y q.1 i j) :
    ((transportTransferWord schema rep w).type=(transportTransferWord schema rep z).type ∧
      ∀ n,PlacementTermMatch X Y
        (transferTypedTerm (transportTransferSchema hS e hLam schema) (transportTransferWord schema rep w) n)
        (transferTypedTerm (transportTransferSchema hS e hLam schema) (transportTransferWord schema rep z) n)) ↔
      w.type=z.type ∧ ∀ n,PlacementTermMatch x y (transferTypedTerm schema w n) (transferTypedTerm schema z n) := by
  apply and_congr_right
  intro hd
  change w.type=z.type at hd
  have h (n : ℕ) : PlacementTermMatch X Y
        (transferTypedTerm (transportTransferSchema hS e hLam schema) (transportTransferWord schema rep w) n)
        (transferTypedTerm (transportTransferSchema hS e hLam schema) (transportTransferWord schema rep z) n) ↔
      PlacementTermMatch x y (transferTypedTerm schema w n) (transferTypedTerm schema z n) := by
    rw [transportTransferTerm,transportTransferTerm]
    unfold transferTypedTerm
    rw [←hd]
    cases E : schema w.type n with
    | none=>rfl
    | some p=>
      simp only [Option.map_some,PlacementTermMatch,PlacementReference.Match,true_and]
      exact hSlot p (w.slots n) (z.slots n)
  exact forall_congr' h

theorem transportTransfer_actualPlain_compare (hMode : SourceUsesTypedPaths schema H)
    {x y : RawPlacementPresentation b} (hx : x∈H) (hy : y∈H)
    (X Y : RawPlacementPresentation c)
    (hSlot : ∀ q i j,
      placementLetterEq X Y (transferLocation hS e hLam q).1 (rep q i) (rep q j) ↔
      placementLetterEq x y q.1 i j)
    (i j : ℕ) :
    ((transportTransferWord schema rep (sourceTransferWord schema x i.unpair.1)).type=
        (transportTransferWord schema rep (sourceTransferWord schema y j.unpair.1)).type ∧
      ∀ n,PlacementTermMatch X Y
        (transferTypedTerm (transportTransferSchema hS e hLam schema)
          (transportTransferWord schema rep (sourceTransferWord schema x i.unpair.1)) n)
        (transferTypedTerm (transportTransferSchema hS e hLam schema)
          (transportTransferWord schema rep (sourceTransferWord schema y j.unpair.1)) n)) ↔
      placementLetterEq (repeatedRaw x) (repeatedRaw y) lam i j := by
  rw [transportTransferWord_compare hS e hLam schema rep _ _ x y X Y hSlot]
  rw [← PlacementWord.mutual_iff x y
    ((sourceTransferWord schema x i.unpair.1).type,transferTypedTerm schema (sourceTransferWord schema x i.unpair.1))
    ((sourceTransferWord schema y j.unpair.1).type,transferTypedTerm schema (sourceTransferWord schema y j.unpair.1))
    (x lam i.unpair.1) (y lam j.unpair.1)
    (sourceTransferWord_reads schema hMode hx _) (sourceTransferWord_reads schema hMode hy _)]
  rw [←placementLetterEq_unfold]
  have hx' := repeatedRaw_slotOriginal x lam i
  have hy' := repeatedRaw_slotOriginal y lam j
  exact ⟨fun h=>letterEq_trans _ _ _ _ _ _ _ (letterEq_trans _ _ _ _ _ _ _ hx' h)
    (letterEq_flip _ _ _ _ _ hy'),
    fun h=>letterEq_trans _ _ _ _ _ _ _ (letterEq_trans _ _ _ _ _ _ _
      (letterEq_flip _ _ _ _ _ hx') h) hy'⟩

theorem transportTransferWord_sourceSlot_measurable [Countable (Rank b)] (i n : ℕ) :
    Measurable (fun x=> (transportTransferWord schema rep (sourceTransferWord schema x i)).slots n) := by
  let f (a : ℕ×ℕ) := match schema a.1 n with
    | none=>0
    | some q=>rep q a.2
  exact (measurable_of_countable f).comp ((sourceTransferHeader_measurable (lam:=lam) i).prodMk
    (sourceTransferSlot_measurable schema i n))

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.transportTransfer_actualPlain_compare
