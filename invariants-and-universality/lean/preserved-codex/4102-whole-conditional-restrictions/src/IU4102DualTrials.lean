import IU4102LookupMerge

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101FiniteBasis IU4101SignedBasis IU4101SingleMatching
open IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101MatchingCertificate
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension IU4101ClosedShapeCode
open IU4101NumericBorel IU4101CoreRequestSequence IU4101SignedDemandRoster IU4101SortedDemandClosure IU4101Fusion IU4101Lock IU4102.Native Classical
noncomputable section
namespace IU4102Physical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
open IU4101LimitActualPath IU4101FrozenAncestors IU4101ClosedPathFreeze IU4101ContinuationDenseLean
open IU4101PhysicalFreeze IU4101TwoSortStage IU4101LimitLocation
open IU4102PreparedSplit IU4101CanonicalRawPoint IU4101Chart IU4101LookupPoolAlignment
open IU4101RecordKeyFilter IU4101PhysicalLookupJoin IU4101RankLabelledDemands IU4101LookupBank
open IU4101PhysicalPacketRoster IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction
open IU4101NumericBorel IU4101FirstSuccessorRestriction IU4101MixedPhysicalPlacement
variable {s : Setting M} {R T A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ H : M.obj}
variable {n₀ n₁ w₀ w₁ a b l₀ l₁ : N M}
open IU4101DepthSort IU4101SelectedTail IU4101OrderedNumericWords IU4101FiniteRenderBorel
open IU4101DualSuccessorPlacement IU4101LookupSeparation IU4101MarkerOwnership
variable (s : Setting M)

def dualRow (d₀ d₁ k i H : M.obj) (z : N M) :=
  let U := lo (hi z)
  let V := hi (hi z)
  let tag := lo (lo z)
  let m := hi (lo z)
  if Over s H d₀ k U ∧ Cross s.P s.B s.C s.E d₀ d₁ (rankIndex s.P k) U V then
    if tag = 0 then trial s d₀ i m U else trial s d₁ i m V
  else 0

theorem dualInside (d₀ d₁ k i H : M.obj) : Inside (dualRow s d₀ d₁ k i H) := by
  let z := Num.norm (V.root M)
  let U := z.hi.lo
  let V := z.hi.hi
  exact graph_exists (Num.cond ((over_code s H d₀ k U).and
    (cross_code s.P s.B s.C s.E d₀ d₁ (Num.const (rankIndex s.P k)) U V))
    (Num.cond (z.lo.lo.eq (Num.const 0))
      (trial_code s d₀ i z.lo.hi U) (trial_code s d₁ i z.lo.hi V)) (Num.const 0))

def BothTrials (d₀ d₁ k i H : M.obj) (x b : N M) :=
  ∀ a c : N M, lo a ≤ 1 → lo c ≤ 1 → hi a ≤ x → hi c ≤ x →
    (∀ U V, cp U V < b → Over s H d₀ k U →
      Cross s.P s.B s.C s.E d₀ d₁ (rankIndex s.P k) U V →
      (if lo a = 0 then trial s d₀ i (hi a) U else trial s d₁ i (hi a) V) =
      (if lo c = 0 then trial s d₀ i (hi c) U else trial s d₁ i (hi c) V)) →
    ∀ U V, Over s H d₀ k U → Cross s.P s.B s.C s.E d₀ d₁ (rankIndex s.P k) U V →
      (if lo a = 0 then trial s d₀ i (hi a) U else trial s d₁ i (hi a) V) =
      (if lo c = 0 then trial s d₀ i (hi c) U else trial s d₁ i (hi c) V)

theorem dualBound (d₀ d₁ k i H : M.obj) (x : N M) : ∃ b, BothTrials s d₀ d₁ k i H x b := by
  let len := cp (1 : N M) (S x)
  have le {u : N M} (tag : lo u ≤ 1) (ux : hi u ≤ x) : u < len := by
    have h := cp_lt (llt (monoL (hi u) tag) (strictR 1 (llt ux (next x))))
    rwa [IU4101DenseMixed.pair_split] at h
  obtain ⟨b,cut⟩ := finite_visible_restriction (dualInside s d₀ d₁ k i H) len
  refine ⟨b,?_⟩
  intro a c a1 c1 ax cx agree U V on test
  have h : ∀ z, z < b → dualRow s d₀ d₁ k i H (cp a z) = dualRow s d₀ d₁ k i H (cp c z) := by
    intro z zb
    simp only [dualRow,lo_cp,hi_cp]
    split
    next g =>
      exact agree _ _ (by rwa [IU4101DenseMixed.pair_split]) g.1 g.2
    exact rfl
  have all := (cut _ _ (le a1 ax) (le c1 cx)).mp h (cp U V)
  simpa only [dualRow,lo_cp,hi_cp,ite_eq_left (And.intro on test)] using all

def CompactTests (d₀ d₁ k i H : M.obj) (x W : N M) :=
  ∀ U V, Cross s.P s.B s.C s.E d₀ d₁ (rankIndex s.P k) U V →
    (∀ y, Occurs s d₀ (rankIndex s.P k) W y → Occurs s d₀ (rankIndex s.P k) U y) →
    ∀ m n : N M, m ≤ x → n ≤ x →
      (trial s d₀ i m U = trial s d₀ i n U → Restricted s H d₀ d₀ k i m n) ∧
      (trial s d₁ i m V = trial s d₁ i n V → Restricted s H d₁ d₁ k i m n) ∧
      (trial s d₀ i m U = trial s d₁ i n V → Restricted s H d₀ d₁ k i m n)

theorem compactTests (h : Batch M) (hd : M.mem d₀ s.P.X) (ht : M.mem d₁ s.P.X)
    (ki : IU4102.succ k i) (ia : M.mem i s.P.a)
    (sub : M.sub H (alphabet (bookOf s h) d₀ k))
    (sub' : M.sub H (alphabet (bookOf s h) d₁ k)) (x : N M) :
    ∃ W, Over s H d₀ k W ∧ CompactTests s d₀ d₁ k i H x W := by
  obtain ⟨b,cut⟩ := dualBound s d₀ d₁ k i H x
  let r := rankIndex s.P k
  let P := fun j => M.mem (symbolAt s.P s.B s.C s.E d₀ r j) H
  have dp : TestCode P := fun j => (symbol_at_code s.P s.B s.C s.E
    (V.const d₀) (Num.const r) j).mem (V.const H)
  let W := positions P b
  refine ⟨W,fun j hj => ((member_positions dp b _).mp ⟨j,hj,rfl⟩).2,?_⟩
  intro U V uv hit m n mx nx
  have inc {A B : N M} (small : cp A B < b) (on : Over s H d₀ k A) :
      ∀ y, Occurs s d₀ r A y → Occurs s d₀ r U y := by
    rintro _ ⟨j,hj,rfl⟩
    obtain ⟨l,hl,read⟩ := (member_positions dp b (look A j)).mpr
      ⟨llt (ll (look_le_self _ _) (cpL _ _)) small,on j hj⟩
    exact hit _ ⟨l,hl,congrArg (symbolAt s.P s.B s.C s.E d₀ r) read⟩
  have z : (0 : N M) ≤ 1 := zle _
  have d := IU823FO.refl (1 : N M)
  have c₀ := cut (cp 0 m) (cp 0 n)
  have c₁ := cut (cp 1 m) (cp 1 n)
  have c₂ := cut (cp 0 m) (cp 1 n)
  simp only [lo_cp,hi_cp,z,d,mx,nx,ite_true,ite_eq_right nz,true_implies] at c₀ c₁ c₂
  refine ⟨?_,?_,?_⟩
  · intro eq A B on tx
    obtain ⟨L,t⟩ := over_copy s h sub' on
    have g := c₀ (fun _ _ sm ok _ =>
      trial_subword s ia ki ⟨rfl,fun _ _ => rfl⟩ ⟨rfl,fun _ _ => rfl⟩ (inc sm ok) eq) A L on t
    exact g.trans (trial_alias s hd ia ki tx _)
  · intro eq A B on tx
    obtain ⟨L,t⟩ := over_copy s h sub on
    have g := c₁ (fun _ _ sm ok ab =>
      trial_subword s ia ki ⟨rfl,fun _ _ => rfl⟩ ⟨rfl,fun _ _ => rfl⟩
        (fun _ e => occurs_other uv (inc sm ok _ (occurs_other (IU4101Lock.cross_reverse ab) e))) eq)
      L A (within_cross s t on) (IU4101Lock.cross_reverse t)
    exact g.trans (trial_alias s ht ia ki tx _)
  intro eq
  exact c₂ (fun _ _ sm on ab => trial_subword s ia ki ab uv (inc sm on) eq)

#print axioms compactTests
end IU4102Physical
