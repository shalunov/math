import IU4101LockGuard
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101ConeSupport IU4101LimitLocation IU4101FrozenAncestors IU4101PhysicalFreeze IU4101TypedGuardTests
open IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords IU4101DepthSort
open IU4101DemandCoordinates IU4101SortedDemandClosure IU4101ContinuationDenseLean
open IU4101SignedDemandRoster IU4101CoreRequestSequence IU4101SingleMatching
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101MatchingCertificate
open IU4101FreezeRoster IU4101ClosedPathFreeze IU4101FiniteTreeExtension IU4101FiniteBasis
open IU4101ClosedShapeCode IU4101SignedBasis IU4101Fusion IU4102.Native Classical
noncomputable section
namespace IU4101Lock
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 50000000
set_option maxRecDepth 17500

variable {P : RawPlan M} {L W U x y : M.obj} {w p q : N M}

variable (s : Setting M) (h : Batch M) {D₀ : M.obj}

theorem moved (act : TreeAction M.omega s.P.a s.L s.W U) (hx : M.mem x s.P.X) :
    ∃ y, M.mem y s.P.X ∧ MovedDiagram M.omega s.P.a s.L s.W U x y := by
  obtain ⟨_,_,_,_,_,_,_,diagram⟩ := s.diagram
  obtain ⟨_,g,_,_,mv,_⟩ :=
    diagram.reindex s.P.H s.P.hw s.trees.height s.trees.ladders s.tower act
  obtain ⟨y,v⟩ := IU4103.total g hx
  exact ⟨y,(IU4103.typed g v).2,((mv x y).mp v).2⟩

theorem filler : ∃ k : N M, active s.P (lo k) :=
  ⟨cp (rankIndex s.P s.z) 0,by rw [lo_cp]; exact (rank_index_actual s.za).2⟩

theorem cover_target (act : TreeAction M.omega s.P.a s.L s.W U)
    (sh : ClosedShape s.P s.L s.W w) (com : Completes s.P.a s.P.I U w)
    (a : active s.P (lo q)) :
    ∃ t, Pre w t ∧ lo w < lo t ∧ ClosedShape s.P s.L s.W t ∧
      Completes s.P.a s.P.I U t ∧ TargetUsed t q := by
  let r := snoc (tab 0 (fun _ => 0)) q
  have h : Member r q := (snoc_member _ _ _).mpr (.inr rfl)
  have activeList (j : N M) (l : j < lo r) : active s.P (lo (look r j)) := by
    rcases (snoc_member _ _ _).mp (show Member r (look r j) from ⟨j,l,rfl⟩) with ⟨i,g,_⟩|e
    · rw [lo_tab] at g
      exact (lt0 i g).elim
    · rwa [← e]
  obtain ⟨t,p,l,v,c,u⟩ := roster_extension s.trees act sh com activeList ⟨q,h⟩
  exact ⟨t,p,l,v,c,u q h⟩

theorem cover_source (act : TreeAction M.omega s.P.a s.L s.W U)
    (sh : ClosedShape s.P s.L s.W w) (com : Completes s.P.a s.P.I U w)
    (a : active s.P (lo p)) :
    ∃ t, Pre w t ∧ lo w < lo t ∧ ClosedShape s.P s.L s.W t ∧
      Completes s.P.a s.P.I U t ∧ SourceUsed t p := by
  obtain ⟨l,m⟩ := act.defined (active_mem a) (hi p).ok
  let k : N M := ⟨l,(act.types m).2.2⟩
  let q := cp (lo p) k
  have r : lo p = lo q := (lo_cp _ _).symm
  have slot : IU4102.rel U (rank s.P.I (lo p)) (hi p).v (hi q).v := by
    unfold q
    rw [hi_cp]
    exact m
  obtain ⟨t,h,l,v,c,use⟩ := cover_target s act sh com (q:=q) (r ▸ a)
  exact ⟨t,h,l,v,c,q,force_pair act v c a r slot use⟩

def Obligations (x : M.obj) (i w u c r b : N M) :=
  Pre w u ∧ lo w < lo u ∧ ClosedShape s.P s.L s.W u ∧
    (CoreTime i → GuardHit (contextOf s h) (hi i) c ∧ OrderedGuard s.P s.L s.W s.R u c r ∧
      Checked s.P s.L s.W x u c) ∧
    (Forth i → active s.P (lo (hi i)) → ∃ j, Meets u (hi i) j) ∧
    (Back i → active s.P (lo (hi i)) → TargetUsed u (hi i)) ∧
    (ReadTime i → AgreesAt s.P s.L s.W x u (hi i) b)

theorem off_core (hx : M.mem x s.P.X) (i : N M) (no : ¬ CoreTime i)
    (sh : ClosedShape s.P s.L s.W w) :
    ∃ u c r b : N M, Obligations s h x i w u c r b := by
  obtain ⟨U,act,com⟩ := actual_temporary_completion s.trees sh
  obtain ⟨v,av⟩ := filler s
  by_cases readNow : ReadTime i
  · obtain ⟨y,hy,mv⟩ := moved s act hx
    obtain ⟨u,b,p,l,g,_,_,proof⟩ := read_guard s.trees act sh com hx hy mv s.basis av (hi i)
    exact ⟨u,0,0,b,p,l,g,fun t => (no t).elim,
      fun f => (f.1 readNow.1).elim,fun a => (a.1 readNow.1).elim,fun _ => proof⟩
  by_cases valid : active s.P (lo (hi i))
  · by_cases forth : Forth i
    · obtain ⟨u,p,l,g,_,source⟩ := cover_source s act sh com (p:=hi i) valid
      exact ⟨u,0,0,0,p,l,g,fun t => (no t).elim,fun _ _ => source,
        fun back => (back.2 forth.2).elim,fun d => (readNow d).elim⟩
    · obtain ⟨u,p,l,g,_,target⟩ := cover_target s act sh com (q:=hi i) valid
      exact ⟨u,0,0,0,p,l,g,fun t => (no t).elim,fun f => (forth f).elim,
        fun _ _ => target,fun d => (readNow d).elim⟩
  · obtain ⟨u,p,l,g,_,_⟩ := cover_target s act sh com av
    exact ⟨u,0,0,0,p,l,g,fun t => (no t).elim,fun _ a => (valid a).elim,
      fun _ a => (valid a).elim,fun d => (readNow d).elim⟩

/-- The sole remaining physical obstruction concerns a single open
row. It quantifies over completions only at this one finite match.
No statement about a sequence of choices or any Borel map occurs. -/
def Miss :=
  ∃ d, M.mem d s.P.X ∧ ∃ j w : N M, ClosedShape s.P s.L s.W w ∧
    ∀ U y, TreeAction M.omega s.P.a s.L s.W U → Completes s.P.a s.P.I U w →
      M.mem y s.P.X → MovedDiagram M.omega s.P.a s.L s.W U (read M h.F d) y →
      ¬ M.mem y (read M h.U j.v)

theorem step_or_miss (a : Actual s h D₀) :
    PhysicalStep (contextOf s h) ∨ Miss s h := by
  apply Classical.or_iff_not_imp_right.mpr
  intro no d hd i w sh
  have hx := (IU4103.typed a.graph (legal_read_old a.graph hd)).2
  by_cases core : CoreTime i
  · have ex : ∃ U y, TreeAction M.omega s.P.a s.L s.W U ∧ Completes s.P.a s.P.I U w ∧
        M.mem y s.P.X ∧ MovedDiagram M.omega s.P.a s.L s.W U (read M h.F d) y ∧
        M.mem y (read M h.U (hi i).v) :=
      Classical.byContradiction fun e => no ⟨d,hd,hi i,w,sh,
        fun V z act com hz mv inRow => e ⟨V,z,act,com,hz,mv,inRow⟩⟩
    obtain ⟨V,y,act,com,hy,mv,inRow⟩ := ex
    obtain ⟨c,cy,guard⟩ := a.bank.open_row _ _ inRow
    obtain ⟨v,av⟩ := filler s
    obtain ⟨u,p,l,g,_,_,ordered,cert,_⟩ := lock_row s.trees act sh com hx hy mv s.basis cy av
    exact ⟨u,c,_,0,p,l,g,fun _ => ⟨guard,ordered,cert⟩,fun f => (f.1 core.1).elim,
      fun b => (b.1 core.1).elim,fun r => (r.2 core.2).elim⟩
  · exact off_core s h hx i core sh

theorem physical_excludes_miss (a : Actual s h D₀)
    (step : PhysicalStep (contextOf s h)) : ¬ Miss s h := by
  rintro ⟨d,hd,j,w,sh,fail⟩
  have hx := (IU4103.typed a.graph (legal_read_old a.graph hd)).2
  obtain ⟨u,c,_,_,pre,_,cl,req,_⟩ := step d hd (coreAt j) w sh
  obtain ⟨inside,_,cert⟩ := req (by simp [CoreTime,coreAt])
  obtain ⟨U,act,com⟩ := actual_temporary_completion s.trees cl
  obtain ⟨y,hy,mv⟩ := moved s act hx
  have enter := inside y (checked_sound s.basis s.trees act hx hy com mv cert)
  simp only [coreAt,hi_cp] at enter
  exact fail U y act (completes_mono pre com) hy mv enter

end IU4101Lock
