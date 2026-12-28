import IU11121RowsRecordedTrial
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

def StagePlan (book : ScaleBook it) (ei : V.mem i V.omegaTwo)
    (pre : Generic (it.stages i).forcing G') (s K A : V.obj)
    (S h E : (GroundAt book ei pre).obj) :=
  let M := GroundAt book ei pre
  let a := fromGround book ei pre
  let f := a (V.app A i)
  let p := pre.name (V.app s i)
  M.Product M.omega M.omega (a K) ∧ WalkingRows M (a K) M.omega f ∧
    ∃ Φ N T r k B, Calibrates M .random (pre.name (it.stages i).carrier)
      (pre.name (it.stages i).relation) Φ N ∧
      InternalTree.Tree M.toSets .random Φ N p T r ∧ Node M.toSets .random N r k ∧
      M.Map f M.omega B ∧ RandomPlan M p r k f S h E

omit [Countable V.obj] in
theorem stage_plan (book : ScaleBook it) (ei : V.mem i V.omegaTwo)
    (pre : Generic (it.stages i).forcing G') (rnd : V.mem i Z)
    (ms : pre.mem (pre.name (V.app s i)) (pre.name (it.stages i).carrier))
    (sq : V.Product V.omega V.omega K)
    (pack : TrialIndex V K V.omega L b a A) (act : V.mem i L)
    {Y b c g μ : (GroundAt book ei pre).obj}
    (law : Data (GroundAt book ei pre) (GroundAt book ei pre).omega Y b c g μ) :
    ∃ S h E, IU11121.Positive (GroundAt book ei pre).toSets b μ S ∧
      StagePlan book ei pre s K A S h E ∧ SpareMap (GroundAt book ei pre) h ∧
      (GroundAt book ei pre).sub E (GroundAt book ei pre).omega := by
  let M := GroundAt book ei pre
  let j := fromGround book ei pre
  have bc : BaseChange V M j := ground_change _ _
  obtain ⟨v,w,sc⟩ := book.complete i ei
  have cal := book.correct i ei v w sc _ pre
  simp only [Forcing.kind,ite_eq_left rnd] at cal
  obtain ⟨T,r,tr,_,mass⟩ := (cal.2.1 (pre.name (V.app s i))).mp ms
  have pr := bc.prod sq
  rw [bc.omega] at pr
  have mf := (pack.2.1 _).mp (pack.2.2.1.2 _ act).1
  have zero := V.laws.infinity.1.1
  have m := (pack.1 _).mp (mf.2 _ zero).1
  have ij : V.InjOn (V.app (V.app A i) V.empty) K :=
    fun _ _ x y e => (pack.2.2.2 _ _ _ _ _ _ act act zero zero x y e).2.2
  have m' := bc.map m
  have ij' := bc.injOn m ij
  rw [bc.omega,← bc.app mf zero,bc.empty] at m'
  rw [← bc.app mf zero,bc.empty] at ij'
  obtain ⟨k,S,h,E,nr,pos,plan⟩ := random_plan (normalized _ _) cal.1 tr mass pr law m' ij'
  have mf' := bc.map mf
  have rows := pack.rows bc act
  rw [bc.omega] at mf' rows
  exact ⟨S,h,E,pos,⟨pr,rows,_,_,_,_,_,_,cal,tr,nr,mf',plan⟩,plan.1,plan.2.1.1⟩

end
end IU11121.Spectra.FreshRows
