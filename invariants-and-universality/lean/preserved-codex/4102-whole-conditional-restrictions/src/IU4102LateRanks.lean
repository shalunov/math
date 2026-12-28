import IU4102JointCut
import IU4102Meld
import IU4102Saturate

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

def AtDepth (s : Setting M) (i : M.obj) (d : N M) :=
  ∃ t : M.obj, M.mem t s.P.a ∧ IU4102.rel s.L t d.v i

def EarlyRank (s : Setting M) (c : N M) (i : M.obj) := ∃ d, d < c ∧ AtDepth s i d

structure LateRank (F : Layout s) (w c : N M) (i : M.obj) : Prop where
  atDepth : ∃ d, c ≤ d ∧ AtDepth s i d
  away : ∀ p q, Meets w p q → Safe (rank s.P.I (lo p)) i
  whereAt : (M.mem i F.k ∧ ∀ j, IU4102.succ i j → M.mem j F.k) ∨ M.mem F.j i

theorem AtDepth.triple (atD : AtDepth s i d) : TripleRank M.omega s.P.a s.z i := by
  obtain ⟨_,_,h⟩ := atD
  exact s.allocation _ _ _ h

theorem AtDepth.suc (atD : AtDepth s i d) : ∃ j, IU4102.succ j i :=
  tripleRankIsSucc s.P.H s.P.hw s.zero atD.triple

theorem LateRank.triple (a : LateRank F w c i) : TripleRank M.omega s.P.a s.z i :=
  a.atDepth.choose_spec.2.triple

theorem LateRank.suc (a : LateRank F w c i) : ∃ j, IU4102.succ j i := a.atDepth.choose_spec.2.suc

theorem LateRank.outside (a : LateRank F w c i) : M.mem i F.k ∨ M.mem F.j i :=
  a.whereAt.imp_left And.left

theorem LateRank.before (a : LateRank F w c i) (early : EarlyRank s c k) : Safe k i := by
  obtain ⟨d,dc,g⟩ := early
  refine ⟨?_,triple_ranks_not_adjacent s.P.H s.zero g.triple a.triple,
    triple_ranks_not_adjacent s.P.H s.zero a.triple g.triple⟩
  rintro rfl
  obtain ⟨p,pa,pg⟩ := g
  obtain ⟨l,cl,q,qa,qg⟩ := a.atDepth
  have eq : d = l := N.ext (s.trees.spaced.noOverlap _ _ _ _ _ pa qa pg qg).2
  exact nlt cl (eq ▸ dc)

theorem LateRank.middle (a : LateRank F w c i) : Safe F.i i := by
  rcases a.whereAt with ⟨ik,all⟩|ji
  · have no : ¬ M.mem F.i F.k := fun e =>
      IU4101.irref s.P.H _ ((IU4103.ordMember s.trees.height F.ka).1 _ e _ (IU4103.succMem F.ki))
    exact ⟨fun e => no (e.symm ▸ ik),
      fun h => no ((IU4103.ordMember s.trees.height F.ka).1 _ ik _ (IU4103.succMem h)),
      fun h => no (all _ h)⟩
  obtain ⟨d,_,t,ta,di⟩ := a.atDepth
  have oi := IU4103.ordMember s.trees.height (s.trees.height.1 _ ta _ (ladderRankBelow s.trees.ladders di))
  have fi := oi.1 _ ji _ (IU4103.succMem F.ij)
  exact ⟨fun e => IU4101.irref s.P.H _ (e ▸ fi),
    fun h => IU4101.irref s.P.H _ (IU4103.succEq s.P.H F.ij h ▸ ji),
    fun h => IU4101.irref s.P.H _ (oi.1 _ fi _ (IU4103.succMem h))⟩

theorem LateRank.other (a : LateRank F.turn v c i) (ik : M.mem i F.k)
    (book : F.Booked w v) (sh : Shape s w) (sv : Shape s v) : LateRank F w c i := by
  have all : ∀ j, IU4102.succ i j → M.mem j F.k := by
    rcases a.whereAt with t|ji
    · exact t.2
    have o := IU4103.ordMember s.trees.height F.ka
    exact (IU4101.irref s.P.H _ (o.1 _ (o.1 _ (o.1 _ ik _ ji) _ (IU4103.succMem F.ij))
      _ (IU4103.succMem F.ki))).elim
  refine ⟨a.atDepth,?_,.inl ⟨ik,all⟩⟩
  intro p q pq
  by_cases pk : M.mem (rank s.P.I (lo p)) F.k
  · have eq := sh.1.2.1 _ _ pq
    obtain ⟨r,rq⟩ := (book.below q (eq ▸ pk)).mp ⟨p,pq⟩
    rw [eq,← sv.1.2.1 _ _ rq]
    exact a.away _ _ rq
  exact ⟨fun e => pk (e.symm ▸ ik),
    fun h => pk ((IU4103.ordMember s.trees.height F.ka).1 _ ik _ (IU4103.succMem h)),
    fun h => pk (all _ h)⟩

end IU4102Physical
