import IU11121RowsAllSettled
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

theorem self_change (V : ZFCModel.{0}) : BaseChange V V id :=
  ⟨Function.injective_id,fun _ _ => ⟨fun m => ⟨_,m,rfl⟩,fun ⟨_,m,e⟩ => e ▸ m⟩,
    rfl,fun _ _ => rfl⟩

theorem own_filter (book : ScaleBook D₀) (gen : Generic D₀.order G₀) (mi : V.mem i J)
    {U : (Before book gen mi).obj} :
    let c := earlier book gen mi
    let G := atStageFilter book gen mi
    AtFilter (Before book gen mi) G (c book.conditions) (c i) U ↔ U = G := by
  let M := Before book gen mi
  let c := earlier book gen mi
  let G := atStageFilter book gen mi
  let P := book.table.code i mi
  have bc : BaseChange V M c := ground_change _ _
  have eq (u) : M.mem u G ↔ M.mem u G ∧ M.mem u (c P.carrier) := by
    refine ⟨fun m => ⟨m,?_⟩,And.left⟩
    obtain ⟨p,mp,rfl⟩ := (before_filter book gen mi _).mp m
    exact (bc.mem _ _).mpr ((P.valid _).mpr ((prefix_generic gen mi).valid _ mp))
  constructor
  · rintro ⟨A,e,h⟩
    obtain ⟨j,a,k,l,rfl⟩ := bc.entry e
    have ji := bc.inject l
    subst j
    obtain rfl := (book.table.conditions _ mi _).mp k
    exact M.laws.ext _ _ fun _ => (h _).trans (eq _).symm
  rintro rfl
  exact ⟨c P.carrier,(bc.edge _ _ _).mpr ((book.table.conditions i mi _).mpr rfl),eq⟩

theorem own_seed (sys : TrialSystem V K L I h A)
    (seed : StageSeed book gen mi L I h τ) :
    let c := earlier book gen mi
    AvailableTape (Before book gen mi) (atStageFilter book gen mi) (c book.conditions)
      (c K) (c L) (c I) (c h) (c A) (c i) (c τ) ((prefix_generic gen mi).name τ) := by
  have bc : BaseChange V (Before book gen mi) (earlier book gen mi) := ground_change _ _
  obtain ⟨sub,start,ready⟩ := TapeSeed.later seed (sys.lift bc) (normalized _ _) (normalized _ _)
    (self_change _)
  refine ⟨⟨_,(own_filter book gen mi).mpr rfl,valued_name _ _ _⟩,?_,sub,start,ready⟩
  rintro T ⟨U,k,v⟩
  rw [(own_filter book gen mi).mp k] at v
  exact v.unique (valued_name _ _ _)

theorem StageFrame.source_le (fr : StageFrame book gen mi W ι H₁)
    (ki : V.mem k i ∨ k = i) {S : (Before book gen mi).obj}
    (av : AvailableTape (Before book gen mi) (atStageFilter book gen mi)
      (earlier book gen mi book.conditions) (earlier book gen mi K) (earlier book gen mi L)
      (earlier book gen mi I) (earlier book gen mi h) (earlier book gen mi A) (earlier book gen mi k)
      (earlier book gen mi τ) S)
    (out : AvailableTape W H₁ (ι book.conditions) (ι K) (ι L) (ι I) (ι h) (ι A) (ι k) (ι τ) X₃) :
    fr.lift S = X₃ := by
  rcases ki with a|e
  · exact fr.source a av out
  subst k
  obtain ⟨U,l,v⟩ := av.value
  rw [(own_filter book gen mi).mp l] at v
  rw [v.unique (valued_name _ _ _)]
  exact fr.read.mp out.value

end
end IU11121.Spectra.FreshRows
