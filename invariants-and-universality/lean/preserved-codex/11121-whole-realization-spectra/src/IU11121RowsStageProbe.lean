import IU11121RowsStagePlan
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

variable {D' Y' F' y' r' S' : W.obj}

variable {names : ReplyNames V}

variable [Countable V.obj] {ei : V.mem i V.omegaTwo}
  {pre : Generic (it.stages i).forcing G'}
  {l' : (GroundAt book' ei pre).obj → (FinalModel gi).obj}
  {z' : (FinalModel gi).obj}

variable {h₄ E₄ S₄ H₄ Y₄ b₄ c₄ g₄ μ₄ a₄ v₄ t₄ u₄ D₄ y₄ : (GroundAt book' ei pre).obj}

theorem StagePlan.project
    (plan : StagePlan book' ei pre s K A S₄ h₄ E₄)
    (gen : Generic it.order G₀) (ge : PrefixFilter it G₀ i = G')
    (gs : s ∈ G₀) (di : Dom V.toSets s i)
    (pack : TrialIndex V K V.omega L b a A) (act : V.mem i L)
    (target : ReadsTarget (FinalModel gen) (finalFilter gen) (finalMap gen book'.conditions)
      (finalMap gen i) (gen.name F) (gen.name τ))
    (l : (GroundAt book' ei pre).obj → (FinalModel gen).obj)
    (gr : ∀ x, l (fromGround book' ei pre x) = finalMap gen x)
    {z : (FinalModel gen).obj}
    (pt : WindowPoint (GroundAt book' ei pre) (FinalModel gen) l
      (GroundAt book' ei pre).omega H₄ z) (sub : (GroundAt book' ei pre).sub H₄ S₄)
    (hit : HasRun (FinalModel gen) (finalFilter gen) (finalMap gen book'.conditions)
      (finalMap gen K) (finalMap gen A) (finalMap gen s) (finalMap gen i) z) :
    ∃ x, (FinalModel gen).Map x (FinalModel gen).omega (FinalModel gen).two ∧
      ProbeBits (FinalModel gen) (l h₄) (l E₄) z x ∧
      (FinalModel gen).app (gen.name F) x = gen.name τ ∧ ¬ ∃ y, l y = x := by
  subst G'
  obtain ⟨sq,rows,Φ,N,T,r,k,B,cal,tr,nr,mf,p⟩ := plan
  have co := calibrated_generic (gᵢ:=pre) (Pᵢ:=book'.table.code i ei) gen ei cal
  obtain ⟨M,bd,mat,rec'⟩ := recorded_trial gen gs pack act l pt.bc gr hit
  obtain ⟨fr⟩ := stage_frame book' gen ei (ground_change it.presentation gen) (normalized _ _)
    (visible_all gen ei) (filter_mem _ _)
  obtain ⟨M',x,bd',bs,ev⟩ := target
  have same : M = M' := fr.det bd bd'
  subst M'
  have mg : pre.name (V.app s i) ∈ CoordinateFilter it G₀ i pre :=
    ⟨s,gs,di,(it.stages i).reflexive _ pre _ (coordinate_value gen ei pre gs di)⟩
  exact ⟨x,bs.1,p.probe cal.1 tr nr sq mf rows co pt.bc mat bs mg pt sub rec',
    ev,mat.fresh (normalized _ _) cal.1 co pt.bc bs⟩

end
end IU11121.Spectra.FreshRows
