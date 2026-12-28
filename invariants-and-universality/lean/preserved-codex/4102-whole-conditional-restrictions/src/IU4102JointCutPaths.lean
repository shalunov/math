import IU4102JointCutSide
import IU4102HiddenKeySigns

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
set_option maxHeartbeats 35000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
open IU4101LimitActualPath IU4101FrozenAncestors IU4101ClosedPathFreeze IU4101ContinuationDenseLean
open IU4101PhysicalFreeze IU4101TwoSortStage IU4101LimitLocation
open IU4102PreparedSplit IU4101CanonicalRawPoint IU4101Chart IU4101LookupPoolAlignment
variable {s : Setting M} {R T a b A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ : M.obj}
variable {θ F₀ t' u' v' h' S' J D p f B : M.obj}
variable {n₀ n₁ : N M}

open IU4101WholeRosterCutoff IU4101SafeRungCutoff IU4101ExtractOldPaths
open IU4101FreezeRoster IU4101ContinuationSeparation IU4101LimitMarkerDigits IU4101PathCutoff
open IU4101LimitSlotBorel IU4101FreeSlotAction
variable {c : N M} {g : Start s} {h : Batch M}

/-- Place both sides' limit paths into one internally indexed family.
The first coordinate tags the side and the second the slot. -/
theorem bothPathRoster (k Y Z : M.obj) :
    ∃ paths, ∀ j : N M, read M paths j.v =
      if lo j = 0 then rawPath k Y (hi j) else rawPath k Z (hi j) := by
  let branch := fun j : N M =>
    if lo j = 0 then rawPath k Y (hi j) else rawPath k Z (hi j)
  let paths := graphSet M.omega (fun x => branch (asN M x))
  let index := Num.norm (V.root M)
  have code : V (base M) (fun x => branch (asN M x)) :=
    V.ite (index.lo.eq (Num.const 0)) (raw_path_code k (V.const Y) index.hi)
      (raw_path_code k (V.const Z) index.hi)
  obtain ⟨maps,rd⟩ := built_graph M.omega (P:=fun _ => True) code (fun _ _ => trivial)
  refine ⟨paths,?_⟩
  intro j
  have read' : read M paths j.v = branch (asN M j.v) := read_old maps ((rd _ _).mpr ⟨j.ok,rfl⟩)
  rw [read',asN_v]

theorem Layout.pathCut (F : Layout s)
    (hy : M.mem Y s.P.X) (hz : M.mem Z s.P.X) (w v : N M) :
    ∃ c : N M, ∀ m n d : N M, IU4102.lim F.k → Mark s w F.k m → Mark s v F.k n → c ≤ d →
      slot s.P s.L s.W (rankIndex s.P F.k) (rawPath F.k Y m) d =
        slot s.P s.L s.W (rankIndex s.P F.k) (rawPath F.k Z n) d →
      rawPath F.k Y m = rawPath F.k Z n := by
  obtain ⟨paths,rd⟩ := bothPathRoster F.k Y Z
  let N' := S (plus (cp 0 w) (cp 1 v))
  refine ⟨pathCutoff paths N' 0,?_⟩
  intro m n d li mw nv late collision
  have gp : ∀ x : N M, x < N' → IU4103.maps (read M paths x.v) M.omega M.omega := by
    intro x _
    rw [rd]
    split
    · exact raw_path_typed s.P F.ka li hy _
    exact raw_path_typed s.P F.ka li hz _
  have cpLe (i : N M) {a b : N M} (ab : a ≤ b) : cp i a ≤ cp i b :=
    ab.elim (fun e => Or.inl (congrArg (cp i) e)) (fun e => le_of_lt (cp_lt (strictR i e)))
  have small₀ : cp 0 m < N' := ltS.mpr (ll (cpLe 0 (marked_le mw)) (leP _ _))
  have small₁ : cp 1 n < N' := ltS.mpr (ll (cpLe 1 (marked_le nv)) (leQ _ _))
  have ar := rank_index_actual (P:=s.P) F.ka
  have diff := fun ne => frozen_same_tree_injective s.trees ar.2
    (show IU4102.lim (rank s.P.I (rankIndex s.P F.k)) by rw [ar.1]; exact li)
    gp small₀ small₁ ne late
  have no : (1 : N M) ≠ 0 := nz
  simp only [rd,lo_cp,hi_cp,ite_true,no,ite_false] at diff
  exact Classical.byContradiction fun ne => diff ne collision

#print axioms bothPathRoster
#print axioms Layout.pathCut

end IU4102Physical
