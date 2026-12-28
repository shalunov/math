import IU11121RowsTapeSeed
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

theorem BaseChange.prefix (bc : BaseChange V W ι) (pr : Forcing.Prefix V.toSets f i r) :
    Forcing.Prefix W.toSets (ι f) (ι i) (ι r) := by
  intro t
  constructor
  · intro m
    obtain ⟨x,mx,rfl⟩ := (bc.members _ _).mp m
    obtain ⟨a,j,y,k,rfl⟩ := (pr _).mp mx
    exact ⟨(bc.mem _ _).mpr a,_,_,(bc.mem _ _).mpr k,bc.ordered _ _⟩
  rintro ⟨m,j,y,k,rfl⟩
  obtain ⟨x,u,e,rfl,rfl⟩ := bc.entry m
  exact (bc.edge _ _ _).mpr ((prefix_at pr).mpr ⟨e,(bc.mem _ _).mp k⟩)

theorem preferred_prefix (pr : Forcing.Prefix V.toSets f i r) :
    Preferred V G C J I L A h p r i S w ↔ Preferred V G C J I L A h p f i S w := by
  unfold Preferred
  simp only [pending_prefix pr (show V.sub i i from fun _ m => m)]

structure TapeJob (book : ScaleBook D₀) (K L I h A k τ p s f : V.obj) : Prop where
  trials : TrialSystem V K L I h A
  later : ∀ i, V.mem i I → V.mem k i
  dom : ∀ i, V.mem i I → Dom V.toSets p i
  ref : Forcing.Refines D₀.order s p
  selected : ∃ φ, AnswerCode (MoveAnswer TapeMove) φ ∧
    Moves book φ I p (tapeRequest V book.conditions K I L A h p k τ) f
  enact : Enacted D₀ I p f s

theorem tape_job [Countable V.obj] (book : ScaleBook D₀) (sys : TrialSystem V K L I h A)
    (later : ∀ i, V.mem i I → V.mem k i) (hp : D₀.order.valid p)
    (dom : ∀ i, V.mem i I → Dom V.toSets p i) (τ : V.obj) :
    ∃ s f, TapeJob book K L I h A k τ p s f := by
  obtain ⟨φ,code⟩ := move_answer_code tape_syntax
  obtain ⟨s,f,ref,mv,en⟩ := optimal_refinement book code hp dom
    (tapeRequest V book.conditions K I L A h p k τ)
  exact ⟨s,f,sys,later,dom,ref,⟨φ,code,mv⟩,en⟩

theorem TapeJob.index (job : TapeJob book K L I h A k τ p s f) (m : V.mem i I) : V.mem i J :=
  (show Supported V J p from job.ref.2.1.1.1).dom (job.dom _ m)

theorem TapeJob.names (job : TapeJob book K L I h A k τ p s f) : ∃ B, V.Map f J B :=
  job.selected.choose_spec.2.1

theorem TapeJob.label (job : TapeJob book K L I h A k τ p s f) (m : V.mem i I) :
    ∃ w, V.atPair f i (V.ordered (V.app s i) w) := by
  obtain ⟨_,_,mv⟩ := job.selected
  obtain ⟨u,pu⟩ := prefix_exists V p i
  obtain ⟨r,pr⟩ := prefix_exists V f i
  obtain ⟨q,w,e,_⟩ := mv.read job.ref.2.1 (job.index m) m pr pu
  exact ⟨w,by rw [job.enact.support.eval (job.enact.active _ _ _ m e)];exact e⟩

theorem select_tape (av : AvailableTape V G C K L I h A k τ S) (sys : TrialSystem V K L I h A)
    (mi : V.mem i I) (pr : Forcing.Prefix V.toSets f i r)
    (choice : ChoiceMove TapeMove V G (V.ordered i (V.ordered (tapeRequest V C K I L A h p k τ) r))
      E x q w) (cal : Calibrates V κ B E Φ N)
    (existsTape : ∃ z, Pending V G C I L h f i S z) :
    Preferred V G C K I L A h p f i S w ∧ PlanAt V K L (V.app h i) (V.app A i) S x w q := by
  obtain ⟨_,cx,_⟩ := (cal.2.2 _ _).mp choice.1
  obtain ⟨_,mh⟩ := sys.masks
  obtain ⟨_,ma⟩ := sys.views
  obtain ⟨z,mz⟩ := existsTape
  obtain ⟨t,pt⟩ := preferred mz K A p
  obtain ⟨a,ca,ref,plan⟩ := av.ready i mi κ Φ N x t cal.1 cx pt.1.1
  have req := choice.2 ⟨a,t,(cal.2.2 _ _).mpr ⟨ca,cx,ref⟩,tape_move_iff.mpr
    ⟨_,_,_,av.value,(mh.2 _ mi).2,(ma.2 _ mi).2,(preferred_prefix pr).mpr pt,plan⟩⟩
  obtain ⟨D,H,t,sv,ht,at',pw,v⟩ := tape_move_iff.mp req
  rw [map_at mh ht,map_at ma at',← av.unique _ sv]
  exact ⟨(preferred_prefix pr).mp pw,v⟩

end
end IU11121.Spectra.FreshRows
