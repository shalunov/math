import IU11121RowsCycleReply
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

variable [Countable V.obj] {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

theorem TapeCycle.achieve (job : TapeCycle book K L I h A k τ p s f)
    (seed : StageSeed book gen mk L I h τ) (gs : s ∈ G₀)
    (fr : StageFrame book gen mi W ι H₁) (m : V.mem i I)
    (av : AvailableTape W H₁ (ι book.conditions) (ι K) (ι L) (ι I) (ι h) (ι A) (ι k) (ι τ) X₃)
    (prior : ∀ j, V.mem j I → V.mem j i →
      Settled W H₁ (ι book.conditions) (ι I) (ι L) (ι h) (ι f) (ι j) X₃) :
    ∃ z y, InClosure W (ι L) X₃ z ∧ SameBits W (ι (V.app h i)) z y ∧
      TapeValue W H₁ (ι book.conditions) (ι f) (ι i) y ∧
      Pending W H₁ (ι book.conditions) (ι I) (ι L) (ι h) (ι f) (ι i) X₃ y ∧
      HasRun W H₁ (ι book.conditions) (ι K) (ι A) (ι p) (ι i) z := by
  let M := Before book gen mi
  let P := book.table.code i mi
  let g := prefix_generic gen mi
  let c := earlier book gen mi
  have bc : BaseChange V M c := ground_change _ _
  obtain ⟨w,S,lab,rfl,here,pref,plan⟩ := job.reply seed gs fr m av prior
  obtain ⟨a,b,k₀⟩ := book.complete i mi
  have cal := book.correct _ mi a b k₀ _ g
  have cg := calibrated_generic gen mi cal
  obtain ⟨F,board⟩ := fr.view.board gen mi fr.outer fr.inside fr.base fr.names cal
  have mat := fr.view.matrix gen g P fr.outer fr.inside fr.base fr.names board
  have d := job.dom i m
  have ds := job.ref.2.2.1 _ d
  have edge := coordinate_refines gen mi g gs job.ref d
  have ref := (cal.2.2 _ _).mp ((edge_equiv M _ _ _).mp edge)
  have mq : g.name (V.app s i) ∈ CoordinateFilter D₀ G₀ i g :=
    ⟨s,gs,ds,(D₀.stages i).reflexive _ g _ (coordinate_value gen mi g gs ds)⟩
  have row := (job.trials.row _ m).lift bc
  obtain ⟨z,zc,eq,rn⟩ := row.realize plan (normalized P g) cal.1 ref.2.1 ref.2.2 here.sub
    cg mq fr.standard fr.base mat
  unfold c at zc eq rn
  simp only [fr.ground] at zc eq rn
  obtain ⟨_,mf⟩ := job.names
  obtain ⟨_,ma⟩ := job.trials.views
  have sp : Supported V J p := job.ref.2.1.1.1
  refine ⟨z,_,zc,eq,(fr.tape mf lab).mpr rfl,
    (fr.pending (j:=i) (fun _ e => e) here.sub).mpr pref.1,
    _,_,_,F,_,fr.cut,(fr.outer.edge _ _ _).mpr (ma.2 _ m).2,
    (fr.outer.edge _ _ _).mpr (sp.at d),?_,board,rn⟩
  rw [fr.names]
  exact evaluated _ _ _

theorem TapeCycle.fully_settled (job : TapeCycle book K L I h A k τ p s f)
    (seed : StageSeed book gen mk L I h τ) (gs : s ∈ G₀)
    (av : AvailableTape W H₁ (ι book.conditions) (ι K) (ι L) (ι I) (ι h) (ι A) (ι k) (ι τ) X₃) (bc : BaseChange V W ι) (std : StandardApp W)
    (inside : ContainsFilter V W ι G₀ H₁) :
    ∀ i, V.mem i I → Settled W H₁ (ι book.conditions) (ι I) (ι L) (ι h) (ι f) (ι i) X₃ := by
  intro i m
  apply settled_induction std _ _ ((bc.mem _ _).mpr m)
  intro j mj prior
  obtain ⟨a,ma,rfl⟩ := (bc.members _ _).mp mj
  obtain ⟨fr⟩ := stage_frame book gen (job.index ma) bc std (visible_all gen (job.index ma)) inside
  obtain ⟨w,S,lab,rfl,here,pref,_⟩ := job.reply seed gs fr ma av
    (fun _ l r => prior _ ((bc.mem _ _).mpr l) ((bc.mem _ _).mpr r))
  obtain ⟨_,mf⟩ := job.names
  exact ⟨_,(fr.tape mf lab).mpr rfl,(fr.pending (j:=a) (fun _ e => e) here.sub).mpr pref.1,
    fun _ t => ((fr.tape mf lab).mp t).symm⟩

end
end IU11121.Spectra.FreshRows
