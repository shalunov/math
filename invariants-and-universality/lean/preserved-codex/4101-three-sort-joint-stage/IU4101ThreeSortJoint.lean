import IU4101ThreeSortScript

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101FiniteBasis IU4101SignedBasis IU4101InternalEnumeration IU4101RawPayload IU4101BottomBoard IU4101BottomRecords
open IU4101TwoSortPhysical IU4101RectangleRows IU4101RectangleGuard IU4101TwoSortOpenStep
open IU4101TwoSortStage IU4101TwoSortCoverage IU4101DualSuccessorPlacement IU4101LookupPoolAlignment
open IU4101FirstSuccessorRecords IU4101FirstSuccessorRestriction IU4101ThirdRecords IU4101ThirdTopPlacement
open IU4101ThreeSortPhysical IU4101ThreeSortRectangle IU4101ThreeSortRows IU4101ThreeSortOpenStep
open IU4101ThreeSortCoverage IU4101ResidualScript IU4101ThreeSortScript IU4102.Native Classical
noncomputable section
namespace IU4101ThreeSortJoint
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 10000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

/-- The combined finite stage: exact semantic coverage at all three
    ranks, required raw coordinates locked, and the next actual Core
    test met in the original topology. Only internal finite numbers
    are returned, so this is the genuine existence inlet to least-code fusion. -/
theorem next_three_joint_stage (P : RawPlan M) {C B z i j G c D O Q p K x q : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j)
    (chart : Chart P.X B G c) (dense : DenseChart G)
    (bank : RowBank P B z G c D O Q)
    (sections : IU311Internal.RawGoodSections M M.omega Q (Aligned p))
    (raw : IU311Internal.Raw M p K) (qX : M.mem q P.X)
    (hL : HasPaths P → Unbounded P.L) (r s w step n : N M) (table : Real M)
    (lookup : UniformLookup table) (sectors : r ≠ s)
    {L U T : N M} (old : Exact3 (Aligned p) z i j x q r s table L U T)
    (qw : IU4102.row B w.v q) (a b d : N M) (bv : Valid z i x b) (dv : Valid2 z i j x d) :
    ∃ l u t h f k : N M,
      let y := render3 P.a z i j (Aligned p) x (residual P f k) r s table (frontier l) (frontier u) (frontier t)
      Initial L l ∧ Initial U u ∧ Initial T t ∧ M.mem y P.X ∧
      Exact3 (Aligned p) z i j x y r s table l u t ∧
      n ≤ lo l ∧ n ≤ lo u ∧ n ≤ lo t ∧
      Occurs (outputAt (Aligned p) z x) l a ∧ Occurs (packedRecord z i x) u b ∧ Occurs (packed2 z i j x) t d ∧
      Secures (P:=P) B y (HasPaths P) n h ∧
      (∀ b, IU4102.row B h.v b → IU4102.row B w.v b ∧ M.mem b (read M O step.v)) := by
  obtain ⟨l,u,t,y,il,iu,it,yX,ex,yr,nl,nu,nt,ca,cb,cd⟩ :=
    cover_three P basis za ia ja zv si sj raw qX r s w n table lookup sectors old qw a b d bv dv
  obtain ⟨nr,nsec⟩ := prefix_force P basis hL yX n
  let w' := joinWord w nr
  have guard : IU4102.row B w'.v y := (basis.join w nr y).mpr ⟨yr,nsec.1⟩
  obtain ⟨l',u',t',h,f,k,pl,pu,pt,qX',ex',hit,cert⟩ :=
    next_three_numeric P basis za ia ja zv si sj chart dense bank sections raw yX hL r s w' step
      table lookup sectors ex guard
  let y' := render3 P.a z i j (Aligned p) x (residual P f k) r s table (frontier l') (frontier u') (frontier t')
  have lock : IU4102.row B nr.v y' := ((basis.join w nr y').mp ((cert y' hit).1)).2
  refine ⟨l',u',t',h,f,k,initial_trans il pl,initial_trans iu pu,initial_trans it pt,qX',ex',
    ll nl pl.1,ll nu pu.1,ll nt pt.1,occurs_mono pl ca,occurs_mono pu cb,occurs_mono pt cd,
    ⟨hit,?_⟩,fun b hb => ⟨((basis.join w nr b).mp (cert b hb).1).1,(cert b hb).2⟩⟩
  intro b hb
  have rb := nsec.2 b ((basis.join w nr b).mp (cert b hb).1).2
  have ry := nsec.2 y' lock
  exact ⟨fun p d h => (ry.1 p d h).symm.trans (rb.1 p d h),
    fun d h => (ry.2 d h).symm.trans (rb.2 d h)⟩

/-- Total actual second-successor record roster. Invalid encodings map to
    a genuine blank-key record. Semantic coverage goes through all valid
    presentations; duplicates are handled when frontiers are extended. -/
def topTarget (z i j x : M.obj) (n : N M) :=
  if Valid2 z i j x n then n else IU4101ThirdTopPlacement.candidate (IU4101FirstSuccessorPlacement.blankCode M) 0

theorem top_target_valid (z i j x : M.obj) (n : N M) : Valid2 z i j x (topTarget z i j x n) := by
  unfold topTarget
  split
  · assumption
  · exact IU4101ThirdTopPlacement.candidate_valid _ _ _ _ _ _

theorem top_target_code {z i j x : Γ → M.obj} (dz : V A z) (di : V A i) (dj : V A j) (dx : V A x)
    {n : Γ → N M} (dn : Num A n) : Num A (fun a => topTarget (z a) (i a) (j a) (x a) (n a)) :=
  Num.cond (valid2_code dz di dj dx dn) dn (Num.const _)

theorem top_target_complete {z i j x o : M.obj} (h : Record2 z i j x o) :
    ∃ n : N M, o = packed2 z i j x (topTarget z i j x n) := by
  obtain ⟨n,hn,hx⟩ := packed2_complete h
  exact ⟨n,by simpa [topTarget,hn] using hx⟩

end IU4101ThreeSortJoint
