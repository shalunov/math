import IU11121RowsLockedClub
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

theorem LockedTable.tag (lk : LockedTable it i X τ L U ψ)
    (cf : V.Cofinality V.omegaOne i) (rnd : V.mem i Z) (ge : PrefixFilter it G₀ i = G')
    (bl : BaseChange (GroundAt book' ei pre) (FinalModel gi) l')
    (gr : ∀ x, l' (fromGround book' ei pre x) = finalMap gi x)
    (mx : (GroundAt book' ei pre).Map x' (GroundAt book' ei pre).omega
      (GroundAt book' ei pre).two) : ∃ z, V.mem z L ∧ gi.name z = l' x' := by
  obtain ⟨step⟩ := random_step gi ei rnd
  obtain ⟨H,t⟩ := filter_inside step.stage step.pref
  subst G'
  obtain ⟨f,bf,gf,_⟩ := evaluation_lift (book'.table.code i ei) pre
    (ground_change step.stage step.pref) t
  have eq : ∀ x, step.before (f x) = l' x := by
    apply lift_unique (book'.table.code i ei) pre (bf.comp step.base) bl
    intro y
    exact (congrArg step.before (gf y)).trans ((step.ground _).trans (gr _).symm)
  obtain ⟨z,mz,e⟩ := lk.full cf gi step _ (bf.stream mx)
  exact ⟨z,mz,e.trans (eq _)⟩

def PrefixAnswers (it : MeasuredIteration V Z V.omegaTwo) (G' : Set V.obj)
    (ψ : Formula) (τ z x : V.obj) :=
  ∃ p ∈ G', Assertion V ψ it.presentation.carrier it.presentation.edges τ z x p

theorem LockedTable.read_tag (lk : LockedTable it i X τ L U ψ)
    (ge : PrefixFilter it G₀ i = G') (mz : V.mem z L)
    (bl : BaseChange (GroundAt book' ei pre) (FinalModel gi) l')
    (gr : ∀ x, l' (fromGround book' ei pre x) = finalMap gi x)
    (mx : (GroundAt book' ei pre).Map x' (GroundAt book' ei pre).omega
      (GroundAt book' ei pre).two) :
    gi.name z = l' x' ↔ ∀ u, V.mem u U →
      (PrefixAnswers it G' (.mem 1 0) τ z u ↔
        (GroundAt book' ei pre).mem (fromGround book' ei pre u) x') := by
  have bw := ground_change it.presentation gi
  refine (bw.subset_ext (lk.small gi _ mz) (stream_subset (bw.streamProduct lk.cells) (bl.stream mx))).trans ?_
  refine forall_congr' fun u => imp_congr_right fun mu => ?_
  have ans : (FinalModel gi).mem (finalMap gi u) (gi.name z) ↔
      PrefixAnswers it G' (.mem 1 0) τ z u := by
    unfold PrefixAnswers
    rw [← ge]
    exact (lk.inputs _ _ mz mu).prefix gi ei
  apply iff_congr ans
  exact (congrArg (fun w => (FinalModel gi).mem w (l' x')) (gr u)).symm.to_iff.trans (bl.mem _ _)

end
end IU11121.Spectra.FreshRows
