import IU11121RowsStageMove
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

def MoveStep (V : ZFCModel.{0}) (φ : Formula) : GroundStep V :=
  fun σ i h y => V.mem i (σ 0) →
    ∃ c e a b u x Y v q w, V.atPair (σ 1) i c ∧ V.atPair (σ 4) i e ∧
      V.atPair (σ 5) i a ∧ V.atPair (σ 6) i b ∧
      Forcing.Prefix V.toSets (σ 2) i u ∧ V.atPair (σ 2) i x ∧ Y = V.ordered i v ∧
      v = V.ordered (σ 3) h ∧ y = V.ordered q w ∧ StageMove V φ c e a b u x Y q w

theorem moveStepD (V : ZFCModel.{0}) (φ : Formula) : StepCode V (MoveStep V φ) := by
  intro idx i h y
  unfold MoveStep
  repeat' first | apply stageMoveD | apply prefixD | apply D.orderedEq |
    apply D.atPair | apply D.imp | apply D.atom | apply D.both | apply D.some

def Moves {d : MeasuredIteration V Z J} (bk : ScaleBook d) (φ : Formula) (I p X f : V.obj) :=
  History V (MoveStep V φ) (push I (push bk.conditions (push p (push X
    (push bk.edges (push bk.carriers (V.env bk.relations))))))) J f

theorem move_history [Countable V.obj] (book : ScaleBook D₀) (code : AnswerCode (MoveAnswer R₁) φ)
    (hp : D₀.order.valid p) (dom : ∀ i, V.mem i I → Dom V.toSets p i) (X : V.obj) :
    ∃ f, Moves book φ I p X f := by
  apply dependent_history (moveStepD V φ) D₀.ord
  intro i mi h _
  by_cases yes : V.mem i I
  · obtain ⟨u,pu⟩ := prefix_exists V p i
    obtain ⟨hu,cond⟩ := valid_prefix hp.1 mi pu
    obtain ⟨a,b,k⟩ := book.complete i mi
    have cal := book.correct i mi a b k
    let P := book.table.code _ mi
    let Y := V.ordered i (V.ordered X h)
    have sp : Supported V J p := hp.1.1
    obtain ⟨q,w,move⟩ := select_stage_move P hu code Y (cond (dom _ yes))
      (b:=(D₀.stages i).relation) (κ:=Forcing.kind V.toSets Z i)
      (fun G g => ⟨_,_,cal G g⟩)
    exact ⟨V.ordered q w,fun _ => ⟨_,_,_,_,u,V.app p i,Y,V.ordered X h,q,w,
      (book.table.conditions i mi _).mpr rfl,(book.table.edges i mi _).mpr rfl,
      (book.table.carrier i mi _).mpr rfl,(book.table.relation i mi _).mpr rfl,
      pu,sp.at (dom _ yes),rfl,rfl,rfl,move⟩⟩
  exact ⟨V.empty,fun m => (yes m).elim⟩

theorem Moves.read (moves : Moves book φ I p X f) (hp : D₀.order.valid p)
    (mi : V.mem i J) (active : V.mem i I)
    (pf : Forcing.Prefix V.toSets f i h) (pu : Forcing.Prefix V.toSets p i u) :
    ∃ q w, V.atPair f i (V.ordered q w) ∧
      StageMove V φ (book.table.code i mi).carrier (book.table.code i mi).edges
        (D₀.stages i).carrier (D₀.stages i).relation u (V.app p i)
          (V.ordered i (V.ordered X h)) q w := by
  obtain ⟨c,e,a,b,v,x,Y,z,q,w,mc,me,ma,mb,pv,ex,ey,ez,eq,m⟩ :=
    History.step moves mi pf active
  obtain rfl := (book.table.conditions _ mi _).mp mc
  obtain rfl := (book.table.edges _ mi _).mp me
  obtain rfl := (book.table.carrier _ mi _).mp ma
  obtain rfl := (book.table.relation _ mi _).mp mb
  obtain rfl := unique_prefix V.laws pu pv
  subst Y z
  obtain ⟨_,mf⟩ := moves.1
  refine ⟨q,w,eq ▸ (mf.2 _ mi).2,?_⟩
  rw [(show Supported V J p from hp.1.1).eval ex]
  exact m

end
end IU11121.Spectra.FreshRows
