import IU11121RowsLockInput
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

variable {R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop}

variable {R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop}

variable {G' : Set V.obj} {U₃ X₃ Y₃ F₃ : W.obj}

variable {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

open IU11121 (Ratio PosRat RatLT Inc FiniteSubset Cylinder Generated Diff UnionSeq)

variable {it : MeasuredIteration V Z V.omegaTwo}

open IU11121 (Meas Pre ProdSet Probability UnionOf)

variable {Z' b' c' g' μ' O₁ a' : W.obj}

variable {book' : ScaleBook it} {gi : Generic it.order G₀}

variable [Countable V.obj] {ei : V.mem i V.omegaTwo}
  {pre : Generic (it.stages i).forcing G'}
  {l' : (GroundAt book' ei pre).obj → (FinalModel gi).obj}
  {x' : (GroundAt book' ei pre).obj}

def FixedOutput (it : MeasuredIteration V Z V.omegaTwo) (book : ScaleBook it)
    (ei : V.mem i V.omegaTwo) (pre : Generic (it.stages i).forcing G') (X τ : V.obj)
    (x D : (GroundAt book ei pre).obj) :=
  let M := GroundAt book ei pre
  let a := fromGround book ei pre
  M.sub D (a X) ∧ ∀ {G} (gen : Generic it.order G), PrefixFilter it G i = G' →
    ∀ l : M.obj → (FinalModel gen).obj, BaseChange M (FinalModel gen) l →
    (∀ v, l (a v) = finalMap gen v) →
    ∀ Y, Space (FinalModel gen) (FinalModel gen).omega Y →
    (FinalModel gen).Map (gen.name τ) Y ((FinalModel gen).power (finalMap gen X)) →
      l D = (FinalModel gen).app (gen.name τ) (l x)

theorem LockedTable.reflect (lk : LockedTable it i X τ L U ψ)
    (gi : Generic it.order G₀) (cf : V.Cofinality V.omegaOne i) (rnd : V.mem i Z) (ge : PrefixFilter it G₀ i = G')
    (mx : (GroundAt book' ei pre).Map x' (GroundAt book' ei pre).omega
      (GroundAt book' ei pre).two) :
    ∃ D, FixedOutput it book' ei pre X τ x' D := by
  let M := GroundAt book' ei pre
  let a := fromGround book' ei pre
  let P := book'.table.code i ei
  have bc := ground_change P pre
  obtain ⟨step⟩ := random_step gi ei rnd
  have inside : ContainsFilter V (FinalModel gi) (finalMap gi) G' step.prefixSet :=
    Eq.mp (congrArg (fun G => ContainsFilter V (FinalModel gi) (finalMap gi) G step.prefixSet)
      ge) step.prefixInside
  obtain ⟨l,bl,gr,_⟩ := evaluation_lift P pre (ground_change it.presentation gi) inside
  obtain ⟨z,mz,e⟩ := lk.tag cf rnd ge bl gr mx
  have input := (lk.read_tag ge mz bl gr mx).mp e
  obtain ⟨H,ih⟩ := filter_inside P pre
  obtain ⟨T,ans⟩ := filter_table it.presentation ψ τ L X bc ih (fun _ m =>
    (initial_inclusion it ei (pre.valid _ m)).1)
  obtain ⟨D,read⟩ := M.cut (a X) (push T (M.env (a z)))
    (fun v => M.atPair (v 1) (v 2) (v 0)) (by sets16410)
  have sub : M.sub D (a X) := fun _ m => ((read _).mp m).1
  refine ⟨D,sub,?_⟩
  intro G gen eq j bj gj Y sy mf
  let W := FinalModel gen
  have bw := ground_change it.presentation gen
  have hit := (lk.read_tag eq mz bj gj mx).mpr input
  have my := (sy _).mpr (bj.stream mx)
  have sub' : W.sub (j D) (finalMap gen X) := by
    rw [← gj]
    exact (bj.sub _ _).mpr sub
  apply (bw.subset_ext sub' ((W.laws.power_spec _ _).mp (mf.2 _ my).1)).mpr
  intro u mu
  have ask : W.mem (finalMap gen u) (j D) ↔ PrefixAnswers it G' ψ τ z u := by
    refine Iff.trans ?_ (ans z u mz mu)
    rw [← gj,bj.mem]
    exact (read _).trans (and_iff_right ((bc.mem _ _).mpr mu))
  refine ask.trans ?_
  unfold PrefixAnswers
  rw [← eq]
  refine ((lk.bits _ _ mz mu).prefix gen ei).symm.trans
    ((lk.outputs W (normalized _ _) _).trans ?_)
  change (∃ y, W.atPair (gen.name τ) (gen.name z) y ∧ W.mem (finalMap gen u) y) ↔ _
  rw [hit]
  exact ⟨fun ⟨_,e,t⟩ => (map_at mf e).symm ▸ t,fun t => ⟨_,(mf.2 _ my).2,t⟩⟩

end
end IU11121.Spectra.FreshRows
