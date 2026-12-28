import IU11121RowsFixedReply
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

theorem ReplyPrediction.impossible
    (pred : ReplyPrediction book' ei pre names Y₄ b₄ c₄ μ₄ a₄ S₄ h₄ E₄ v₄ t₄)
    (basis : ReplyBasis V names)
    (law : Data (GroundAt book' ei pre) (GroundAt book' ei pre).omega Y₄ b₄ c₄ g₄ μ₄)
    (r : RosterLift (GroundAt book' ei pre) Y₄ c₄ (fromGround book' ei pre names.ground)
      (fromGround book' ei pre names.field) a₄)
    (lock : LockedTable it i names.box names.answers L U ψ)
    (cf : V.Cofinality V.omegaOne i) (rnd : V.mem i Z) : False := by
  let M := GroundAt book' ei pre
  let a := fromGround book' ei pre
  have bc : BaseChange V M a := ground_change _ _
  have std : StandardApp M := normalized _ _
  obtain ⟨ps,cl,sp,es,out,test⟩ := pred
  obtain ⟨u,cu⟩ := cl.list std r.2.1
  obtain ⟨y,my,ar⟩ := (basis.1.lift bc).pack sp.1 es out.1 cu.1
  have qr : TapeQuery M Y₄ b₄ μ₄ a₄ (a names.key) y h₄ E₄ t₄ u S₄ :=
    ⟨ar,sp,out.1,cu,ps⟩
  obtain ⟨G,g,eg,hg,j,cj,z,pz,_⟩ := test S₄ (fun _ m => m) ps
  obtain ⟨D,fx⟩ := lock.reflect (book':=book') (ei:=ei) (pre:=pre) g cf rnd eg my
  have ans := fx.reply my eg hg pz.bc cj
  have ag := basis.agrees law r hg pz.bc cj
  obtain ⟨H,ref⟩ := qr.pull pz.bc std (normalized _ _) law hg.1 r.1 hg.2.1.1 ag ans
  obtain ⟨G',gen,ge,has,l,gr,w,pH,pS,x,mx,probe,fresh,post⟩ := test H ref.2.1 ref.2.2
  have ans' := fx.reply my ge has pH.bc gr
  have ag' := basis.agrees law r has pH.bc gr
  have read := out.read pS (fun _ m => m) (law.sub ps.1) ag' has.1 has.2.1.1 post
  have eq : l (a V.omegaOne) = (FinalModel gen).omegaOne :=
    (gr _).trans (iteration_omegaOne gen)
  exact fresh (qr.trap pH.bc (normalized _ _) eq law has.1 r.1 has.2.1.1 ag' ans'
    ref pH mx has.2.2.1 probe read)

end
end IU11121.Spectra.FreshRows
