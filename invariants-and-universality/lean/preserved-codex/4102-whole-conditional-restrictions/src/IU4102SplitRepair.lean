import IU4102SplitExchange
import IU4102Ordinary
import IU4102InsertMiddleStage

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
variable {l' m' b₀ b₁ : N M}

variable {σ τ : M.obj}
variable (F : Layout s)

private theorem fixesMarks (sw : ∀ x y, IU4102.val σ x y → Exchange b₀.v b₁.v x y)
    (u : ¬ Mark s w k b₀) (v' : ¬ Mark s w k b₁) :
    ∀ (m : N M) y, Mark s w k m → IU4102.val σ m.v y → m.v = y := by
  intro x y used e
  rcases sw _ _ e with ⟨eq,_⟩|⟨eq,_⟩|⟨_,_,eq⟩
  · exact (u ((N.ext eq : x = b₀) ▸ used)).elim
  · exact (v' ((N.ext eq : x = b₁) ▸ used)).elim
  exact eq.symm

theorem Layout.privateRepair (sh : Shape s w) (sv : Shape s v)
    (sib : Siblings M.omega s.P.a s.L s.W F.k b₀.v l.v)
    (oa : ¬ Mark s w F.k b₀) (ol : ¬ Mark s w F.k l)
    (pa : ¬ Incident F.c₀ b₀.v) (pl : ¬ Incident F.c₀ l.v) :
    ∃ U T, F.Actions U T ∧ FixTargets s U w ∧ FixTargets s T v ∧ IU4102.rel U F.k b₀.v l.v := by
  obtain ⟨σ,row,ab,sw⟩ := siblingExchange s.P.H b₀.ok l.ok sib
  obtain ⟨f,perm,id'⟩ := identityRow s.P.H M.omega
  have fix {k : M.obj} : SameFibreRow M.omega s.P.a s.L s.W k f :=
    SameFibreRow.stationary perm id'
  have patch : PatchRespects F.c₀ F.c₁ F.p₀ F.p₁ F.q₀ F.q₁ F.e₀ F.e₁ σ f f f f f :=
    splitPrivatePatch pa pl sw id'
  obtain ⟨U,T,act,low,low',one,two⟩ :=
    jointRows s.P.H s.trees s.zero s.allocation F.ki F.ij F.ka row fix fix fix fix fix patch
  exact ⟨_,_,act,F.fixActiveRows sh act.left low one (fixesMarks sw oa ol)
      (fun _ _ _ => id' _ _) (fun _ _ _ => id' _ _),
    F.fixActiveRows sv act.right low' two (fun _ _ _ => id' _ _)
      (fun _ _ _ => id' _ _) (fun _ _ _ => id' _ _),
    (ActiveRows.read act.left F.ka row.1 one.first _ _).mpr ab⟩

theorem Layout.commonRepair (sh : Shape s w) (sv : Shape s v) (book : F.Booked w v)
    (sib : Siblings M.omega s.P.a s.L s.W F.k b₀.v l.v)
    (oa : ¬ Mark s w F.k b₀) (ol : ¬ Mark s w F.k l)
    (ca : SharedIndex F.c₀ F.c₁ b₀.v b₁.v) (cl : SharedIndex F.c₀ F.c₁ l.v l'.v) :
    ∃ U T, F.Actions U T ∧ FixTargets s U w ∧ FixTargets s T v ∧
      IU4102.rel U F.k b₀.v l.v ∧ IU4102.rel T F.k b₁.v l'.v := by
  have sib' := (ca.sameParent F.left.common F.right.common).symm.trans
    (sib.trans (cl.sameParent F.left.common F.right.common))
  obtain ⟨σ,row,ab,sw⟩ := siblingExchange s.P.H b₀.ok l.ok sib
  obtain ⟨τ,row',ab',sw'⟩ := siblingExchange s.P.H b₁.ok l'.ok sib'
  obtain ⟨f,perm,id'⟩ := identityRow s.P.H M.omega
  have fix {k : M.obj} : SameFibreRow M.omega s.P.a s.L s.W k f :=
    SameFibreRow.stationary perm id'
  have patch : PatchRespects F.c₀ F.c₁ F.p₀ F.p₁ F.q₀ F.q₁ F.e₀ F.e₁ σ τ f f f f :=
    splitSharedPatch F.left.common F.right.common ca cl sw sw' id'
  obtain ⟨U,T,act,low,low',one,two⟩ :=
    jointRows s.P.H s.trees s.zero s.allocation F.ki F.ij F.ka row row' fix fix fix fix patch
  exact ⟨_,_,act,F.fixActiveRows sh act.left low one (fixesMarks sw oa ol)
      (fun _ _ _ => id' _ _) (fun _ _ _ => id' _ _),
    F.fixActiveRows sv act.right low' two (fixesMarks sw'
      (mt (book.shared _ _ ca).mpr oa) (mt (book.shared _ _ cl).mpr ol))
      (fun _ _ _ => id' _ _) (fun _ _ _ => id' _ _),
    (ActiveRows.read act.left F.ka row.1 one.first _ _).mpr ab,
    (ActiveRows.read act.right F.ka row'.1 two.first _ _).mpr ab'⟩

#print axioms Layout.commonRepair
#print axioms Layout.privateRepair
end IU4102Physical
