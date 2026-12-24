import IUPrintedActualMasterBankStock
universe u v w
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false

theorem printedDependentRestriction_open {I : Type u} {J : Type v}
    (A : J→Type w) [∀ j, TopologicalSpace (A j)] [∀ j,Nonempty (A j)] (e : I↪J) :
    IsOpenQuotientMap (fun d : (j : J)→A j=>fun i=>d (e i)) := by
  let F := payloadSplit A (range e)
  let G := (Homeomorph.piCongrLeft (Y:=fun j : range e=>A j.val)
    (Equiv.ofInjective e e.injective)).symm
  have h : (fun d : (j : J)→A j=>fun i=>d (e i))=fun d=>G (F d).1 := rfl
  rw [h]
  exact ⟨fun x=>⟨F.symm (G.symm x,fun j=>Classical.choice (inferInstance : Nonempty (A j.val))),by
      rw [F.apply_symm_apply]
      exact G.apply_symm_apply x⟩,
    G.continuous.comp (continuous_fst.comp F.continuous),
    G.isOpenMap.comp (isOpenMap_fst.comp F.isOpenMap)⟩

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a}

def ActualMasterBank.bottom (A : ActualMasterBank U S k) : U.ActualBottomBank S k :=
  fun x=>A (.payload (actualBottomRank k) rfl x)

theorem ActualMasterBank.bottom_open :
    IsOpenQuotientMap (ActualMasterBank.bottom : ActualMasterBank U S k→U.ActualBottomBank S k) :=
  printedDependentRestriction_open ActualMasterSite.Fibre
    ⟨fun x=>.payload (actualBottomRank k) rfl x, fun _ _ h=> eq_of_heq (ActualMasterSite.payload.inj h).2⟩

def ActualMasterBank.pathAt (A : ActualMasterBank U S k) (r : Rank a) (h : IsSuccLimit r.1) :
    U.VertexQuotient S k r→ℕ→ℕ :=
  fun x=>A (.path r h x)

theorem ActualMasterBank.pathAt_open (r : Rank a) (h : IsSuccLimit r.1) :
    IsOpenQuotientMap (fun A : ActualMasterBank U S k=>A.pathAt r h) :=
  printedDependentRestriction_open ActualMasterSite.Fibre
    ⟨fun x=>.path r h x, fun _ _ he=> eq_of_heq (ActualMasterSite.path.inj he).2⟩

theorem ActualMasterBank.pathDistinct_residual [Countable (Rank a)] :
    {A : ActualMasterBank U S k | U.ActualPathBankDistinct S k A.readFields.paths}∈residual _ := by
  let I := {r : Rank a // IsSuccLimit r.1}
  have hi (z : I) := residual_preimage_of_openQuotientMap
    (ActualMasterBank.pathAt_open (U:=U) (S:=S) (k:=k) z.1 z.2)
    (printedPathBank_genericDistinct_afterFixedWarps (U.actualVertexOwnerAt S k z.1)
      (U.actualSitePathWarp S k z.1 z.2))
  exact (eventually_countable_forall.mpr hi).mono fun A h r hr=>h ⟨r,hr⟩

theorem ActualMasterBank.bottomDistinct_residual :
    {A : ActualMasterBank U S k | Injective A.bottom}∈residual _ := by
  letI := U.countableActualVertexOwners S k (actualBottomRank k)
  exact residual_preimage_of_openQuotientMap ActualMasterBank.bottom_open printedPathBank_genericDistinct

theorem ActualMasterBank.bottomTests_residual [Countable (Rank a)]
    (gap : PrintedWidthTwo (L:=L) a) (T : U.ThreeViewBottomTests S k) :
    {A : ActualMasterBank U S k | T.admitsBank U S k gap A.bottom ∧
      T.admitsReshuffles U S k A.bottom}∈residual _ :=
  residual_preimage_of_openQuotientMap ActualMasterBank.bottom_open
    (inter_mem (T.admits_genericBanks U S k gap) (T.admits_genericReshuffles U S k))

theorem ActualMasterBank.nonbitTests_residual [Countable (Rank a)]
    (gap : PrintedWidthTwo (L:=L) a) (T : U.ThreeViewBottomTests S k) :
    {A : ActualMasterBank U S k | (Injective A.bottom ∧
      (T.admitsBank U S k gap A.bottom ∧ T.admitsReshuffles U S k A.bottom)) ∧
        U.ActualPathBankDistinct S k A.readFields.paths}∈residual _ :=
  inter_mem (inter_mem ActualMasterBank.bottomDistinct_residual
    (ActualMasterBank.bottomTests_residual gap T)) ActualMasterBank.pathDistinct_residual

theorem ActualMasterBank.readFields_payload (A : ActualMasterBank U S k) :
    A.readFields.payload=U.actualLiftBottomBank S k A.bottom := by
  funext r h x
  have e : r=actualBottomRank k := Subtype.ext h
  subst r
  rfl

theorem exists_actualMaster_and_nonbit [Countable (Rank a)]
    (gap : PrintedWidthTwo (L:=L) a) (T : U.ThreeViewBottomTests S k)
    (R : Set (ActualMasterBank U S k)) (hR : R∈residual _) :
    ∃ A : ActualMasterBank U S k, A∈R ∧
      ∃ B : U.ActualNonbitBank S k gap T,
        T.admitsReshuffles U S k B.bottom ∧
        A.readFields.actualAmalgam=B.amalgam U S k gap A.readFields.bits := by
  letI : PolishSpace (ActualMasterBank U S k) :=
    inferInstanceAs (PolishSpace ((i : ActualMasterSite U S k)→i.Fibre))
  have h := inter_mem hR (ActualMasterBank.nonbitTests_residual gap T)
  obtain ⟨A,hA,hB⟩ := (dense_of_mem_residual h).nonempty
  refine ⟨A,hA,⟨A.bottom,hB.1.1,hB.1.2.1,A.readFields.paths,hB.2⟩,hB.1.2.2,?_⟩
  unfold ActualNonbitBank.amalgam
  congr 1
  change A.readFields=⟨A.readFields.bits,U.actualLiftBottomBank S k A.bottom,A.readFields.paths⟩
  generalize e : A.readFields=G
  have hEq : G.payload=U.actualLiftBottomBank S k A.bottom := e ▸ A.readFields_payload
  cases G
  simp_all

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.ActualMasterBank.nonbitTests_residual
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.exists_actualMaster_and_nonbit