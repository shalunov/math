import IU4102Task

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

/-- One depth controlling old incidence, within-side separation of the
source and moved paths, and the ranks of all future high rungs. -/
structure CutSide (F : Layout s) (D Y : M.obj) (w c : N M) : Prop where
  safe : Clear s w c
  sep : ∀ z flag, (z = D ∧ flag = false) ∨ (z = Y ∧ flag = true) →
    ∀ j l d : N M, j < lo (chosen s.P w) → l < lo (chosen s.P w) → c ≤ d →
      ranked (ranks s.P w) j = ranked (ranks s.P w) l →
      read M (traces s.P z w flag) j.v ≠ read M (traces s.P z w flag) l.v →
      slot s.P s.L s.W (ranked (ranks s.P w) j) (read M (traces s.P z w flag) j.v) d ≠
        slot s.P s.L s.W (ranked (ranks s.P w) l) (read M (traces s.P z w flag) l.v) d
  late : ∀ r l d, TargetUsed w (cp r l) → IU4102.lim (rank s.P.I r) →
    M.mem F.k (rank s.P.I r) → c ≤ d → M.mem F.j (rank s.P.I (rungIndex s.P s.L r d))

variable (F : Layout s)

theorem Layout.rungCut (sh : Shape s w) :
    ∃ c : N M, ∀ r l d, TargetUsed w (cp r l) → IU4102.lim (rank s.P.I r) →
      M.mem F.k (rank s.P.I r) → c ≤ d → M.mem F.j (rank s.P.I (rungIndex s.P s.L r d)) := by
  let J := rankIndex s.P F.j
  let f := fun m => S (firstRung s.P s.L J (lo (lo (look w m))))
  have inside : Inside f := graph_exists
    (first_rung_code s.P s.L (Num.const J) ((Num.const w).look (Num.norm (V.root M))).lo.lo).s
  refine ⟨stack f (lo w),?_⟩
  rintro r l d ⟨p,hit⟩ lim above late
  have same : lo p = r := (sh.1.2.1 _ _ hit).trans (lo_cp _ _)
  have ar : active s.P r := same ▸ sh.2.2 _ _ hit
  have ord := IU4103.ordMember s.trees.height (active_mem ar)
  have jr := succStaysInLimit s.P.H ord lim (succStaysInLimit s.P.H ord lim above F.ki) F.ij
  have ja := s.trees.height.1 _ (active_mem ar) _ jr
  have read : rank s.P.I J = F.j := (rank_index_actual ja).1
  obtain ⟨m,mw,mp⟩ := hit
  have small := ll (IU4101LookupBank.stack_traces_bound inside mw) late
  unfold f at small
  rw [mp,lo_cp,same] at small
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  have higher := rung_increasing s.trees.ladders diag ar lim (Sle.mp small)
  have target := (first_rung_exact s.trees.ladders diag ar lim (read.symm ▸ jr :
    M.mem (rank s.P.I J) (rank s.P.I r))).1
  obtain ⟨rankIn,_,rankEq⟩ := rung_actual s.trees.height s.trees.ladders diag ar lim d
  rw [rankEq,← read]
  rcases target with lt|eq
  · exact (ord.2 _ rankIn) _ higher _ lt
  exact eq.symm ▸ higher

theorem Layout.cutSide (mv : Move s R D Y₀) (sh : Shape s w) (hw : Holds s R w) :
    ∃ c, CutSide F D Y₀ w c := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  have rows := actual_old_paths mv.per sh hw ((s.P.raw _).mpr mv.source)
    ((s.P.raw _).mpr mv.target) mv.acts
  obtain ⟨b,high⟩ := F.rungCut sh
  obtain ⟨c,bc,safe,src,tgt⟩ := actual_common_cutoff diag s.trees sh rows b
  refine ⟨c,safe,?_,fun r l d hit li above cd => high r l d hit li above
    (ll (le_of_lt bc) cd)⟩
  rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact src
  exact tgt

theorem CutSide.raise {F : Layout s} (cut : CutSide F D Y w c) (cd : c ≤ d) :
    CutSide F D Y w d :=
  ⟨fun _ _ _ h j dn => cut.safe _ _ _ h j (ll cd dn),
    fun _ _ f _ _ _ h j dn => cut.sep _ _ f _ _ _ h j (ll cd dn),
    fun _ _ _ hit li above dn => cut.late _ _ _ hit li above (ll cd dn)⟩

#print axioms Layout.rungCut
#print axioms Layout.cutSide
#print axioms CutSide.raise

end IU4102Physical
