import IU11121RowsKeepPending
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

abbrev Before (book : ScaleBook D₀) (gen : Generic D₀.order G₀) (mi : V.mem i J) :=
  extension (book.table.code i mi) (prefix_generic gen mi)

abbrev earlier (book : ScaleBook D₀) (gen : Generic D₀.order G₀) (mi : V.mem i J) : V.obj → (Before book gen mi).obj :=
  check (book.table.code i mi) (prefix_generic gen mi)

abbrev atStageFilter (book : ScaleBook D₀) (gen : Generic D₀.order G₀) (mi : V.mem i J) : (Before book gen mi).obj :=
  filterObj (book.table.code i mi) (prefix_generic gen mi)

theorem before_filter (book : ScaleBook D₀) (gen : Generic D₀.order G₀) (mi : V.mem i J) :
    ContainsFilter V (Before book gen mi) (earlier book gen mi)
      (PrefixFilter D₀ G₀ i) (atStageFilter book gen mi) :=
  filter_mem _ _

structure StageFrame (book : ScaleBook D₀) (gen : Generic D₀.order G₀) (mi : V.mem i J)
    (W : ZFCModel.{0}) (ι : V.obj → W.obj) (H₁ : W.obj) where
  outer : BaseChange V W ι
  standard : StandardApp W
  current : Set V.obj
  view : Visible D₀ G₀ i current
  inside : ContainsFilter V W ι current H₁
  lift : (Before book gen mi).obj → W.obj
  base : BaseChange (Before book gen mi) W lift
  ground : ∀ x, lift (earlier book gen mi x) = ι x
  cut : AtFilter W H₁ (ι book.conditions) (ι i) (lift (atStageFilter book gen mi))

theorem stage_frame (book : ScaleBook D₀) (gen : Generic D₀.order G₀) (mi : V.mem i J)
    (bc : BaseChange V W ι) (std : StandardApp W)
    (view : Visible D₀ G₀ i G') (inside : ContainsFilter V W ι G' H₁) :
    Nonempty (StageFrame book gen mi W ι H₁) := by
  obtain ⟨U,m⟩ := locate_filter mi book bc H₁
  have hf := (view.filter gen mi book bc inside).mp m
  obtain ⟨l,bl,c,_⟩ := evaluation_lift (book.table.code i mi) (prefix_generic gen mi) bc hf
  refine ⟨bc,std,G',view,inside,l,bl,c,(view.filter gen mi book bc inside).mpr ?_⟩
  intro z
  refine (bl.members (atStageFilter book gen mi) z).trans ?_
  constructor
  · rintro ⟨y,my,rfl⟩
    obtain ⟨p,mp,rfl⟩ := (before_filter book gen mi _).mp my
    exact ⟨p,mp,(c p).symm⟩
  rintro ⟨p,mp,rfl⟩
  exact ⟨_,(before_filter book gen mi _).mpr ⟨p,mp,rfl⟩,c p⟩

theorem StageFrame.names (fr : StageFrame book gen mi W ι H₁) (x) :
    fr.lift ((prefix_generic gen mi).name x) =
      evaluate W (fr.lift (atStageFilter book gen mi)) (ι x) := by
  rw [← fr.ground x]
  exact ((valued_name _ _ x).lift fr.base).unique (evaluated _ _ _)

theorem StageFrame.read (fr : StageFrame book gen mi W ι H₁) :
    StageValue W H₁ (ι book.conditions) (ι i) (ι x) y₁ ↔
      fr.lift ((prefix_generic gen mi).name x) = y₁ := by
  constructor
  · rintro ⟨U,m,v⟩
    have eq := fr.view.filter (U₃:=U) gen mi book fr.outer fr.inside
    obtain rfl := (eq.mp m).unique ((fr.view.filter gen mi book fr.outer fr.inside).mp fr.cut)
    exact (fr.names x).trans ((evaluated _ _ _).unique v)
  rintro rfl
  exact ⟨_,fr.cut,by rw [fr.names];exact evaluated _ _ _⟩

theorem StageFrame.keeps (fr : StageFrame book gen mi W ι H₁) (ji : V.mem j i) :
    Keeps (Before book gen mi) W fr.lift (atStageFilter book gen mi) H₁
      (earlier book gen mi book.conditions) (earlier book gen mi j) := by
  have mj := D₀.ord.1 _ mi _ ji
  let c := earlier book gen mi
  have bc : BaseChange V (Before book gen mi) c := ground_change _ _
  intro a p e m
  obtain ⟨u,A,k,l,rfl⟩ := bc.entry e
  have eq := bc.inject l
  subst u
  obtain rfl := (book.table.conditions _ mj _).mp k
  obtain ⟨q,mq,rfl⟩ := (bc.members _ _).mp m
  have val := ((book.table.code _ mj).valid _).mp mq
  obtain ⟨hq,sp⟩ := initial_inclusion D₀ mj val
  change W.mem (fr.lift (earlier book gen mi q)) H₁ ↔ _
  rw [fr.ground,fr.inside.read fr.outer,(before_filter book gen mi).read bc]
  exact ⟨fun m => (visible_earlier gen mi ji).prior
    ((prefix_equiv gen mj hq (fun _ d => sp.dom d)).mpr (fr.view.sub m)),fun m => fr.view.prior m⟩

theorem StageFrame.sub (fr : StageFrame book gen mi W ι H₁) :
    W.sub (fr.lift (atStageFilter book gen mi)) H₁ := by
  obtain ⟨_,_,h⟩ := fr.cut
  exact fun _ m => ((h _).mp m).1

end
end IU11121.Spectra.FreshRows
