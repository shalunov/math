import IU4102LongStage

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
variable {s : Setting M} {R T a b A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ : M.obj}
variable {θ F₀ t' u' v' h' S' J D p f B : M.obj}
variable {n₀ n₁ w₀ w₁ : N M}
open IU4101WholeRosterCutoff IU4101SafeRungCutoff IU4101ExtractOldPaths
open IU4101FreezeRoster IU4101ContinuationSeparation IU4101LimitMarkerDigits IU4101PathCutoff
open IU4101LimitSlotBorel IU4101FreeSlotAction
open IU4101DistinctRows IU4101ProjectedRoster IU4101ContinuationRoster IU4101LateSlotsFresh
open IU4101RungSpacing IU4101DistinctOldMatches IU4101OrderedNumericWords
variable {c u₀ u₁ p₀' p₁' q₀' q₁' : N M} {F : Layout s} {g : Start s}

/-- Preserve both old finite matches while fitting arbitrarily long continuations.
The tests freeze the marked paths before the common cutoff. The later slots are
merged by original physical images, including private paths at a limit split. -/
theorem initialPair (g : Start s) (h : Batch M) (ad : IU4102.AD M.omega)
    (act : Actual s h D₀) (real' : g.Physical h d₀ d₁)
    (num : PairNumbering M.omega I z o) (bank : ColumnBank M.omega s.P.a I z o e N₀)
    (chart : PhysicalChart M.omega s.P.a I z o N₀ s.P.X p) :
    g.EqualBegin I z o N₀ := by
  intro R T Y₀ Y₁ x₀ x₁ a₀ a₁ pair sx₀ sx₁ hx₀ hx₁
  let F := g.layout
  have orig := (pairedBase real' a₀ a₁ pair).typed
  obtain ⟨w,v,pw,pv,sh,sv,hw,hv,book,_,_⟩ :=
    F.saturate a₀.per a₁.per sx₀ sx₁ hx₀ hx₁
  obtain ⟨c,cu,cv,cross⟩ := jointCut h g act real' a₀ a₁ pair sh sv hw hv
  obtain ⟨fw,sw,ew⟩ := closedAt a₀ sh hw (S c)
  obtain ⟨fv,st,ev⟩ := closedAt a₁ sv hv (S c)
  obtain ⟨u₀,u₁,pu,pt,su,ss,hu,ht,book',orig₀,orig₁⟩ :=
    F.saturate a₀.per a₁.per sw st ew ev
  have fr := frozenOrigin a₀.per sh sv hw book su hu orig₀
  have fr' := frozenOrigin a₁.per sv sh hv (F.turnBooked book) ss ht orig₁
  obtain ⟨l₀,g₀⟩ := nearStart F h act real'.1 num bank chart a₀ sh hw cu su hu
  obtain ⟨l₁,g₁⟩ := nearStart F h act real'.2.1 num bank chart a₁ sv hv cv ss ht
  refine ⟨plus l₀ l₁,?_⟩
  intro Y Z hy hz ty ny nz py pz n
  obtain ⟨inc,bottom,same₀,rows⟩ := g₀ _ (leP _ _) _ hy ny py
  obtain ⟨inc',bottom',same₁,rows'⟩ := g₁ _ (leQ _ _) _ hz nz pz
  have run := continuedShape n a₀.per cu sh su hu fr pu rows
  have run' := continuedShape n a₁.per cv.flip sv ss ht fr' pt rows'
  have comp := compatibleContinued a₀ a₁ orig ty hy hz sh sv hw hv book cu cv cross
    (preparedInjective act real'.1) same₀ same₁ su ss hu ht fr fr' run run'
  obtain ⟨u,mu,shu⟩ := meldShape F.ka a₀.per a₁.per run run' comp
  obtain ⟨t,mt,sht⟩ := meldShape F.ka a₁.per a₀.per run' run comp.rev
  have sync := meldSync F.ka a₀.per a₁.per mu mt
  obtain ⟨left,pre,outer⟩ := meldStage a₀ a₁.per hy cu cv.flip sh sv hw book su ss hu ht
    book' fr inc bottom pu rows mu shu
  obtain ⟨right,pre',outer'⟩ := meldStage a₁ a₀.per hz cv.flip cu.flip.flip sv sh hv (F.turnBooked book)
    ss su ht hu (F.turnBooked book') fr' inc' bottom' pt rows' mt sht
  exact ⟨u,t,structural_prefix_trans pw (structural_prefix_trans fw (structural_prefix_trans pu pre)),
    structural_prefix_trans pv (structural_prefix_trans fv (structural_prefix_trans pt pre')),
    g.continueReady ad pair hu ht su ss book' left right pre pre' outer outer' sync⟩

#print axioms initialPair
end IU4102Physical
