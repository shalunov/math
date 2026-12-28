import IU11121RowsSuccessorRead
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

theorem successor_filter (gen : Generic D₀.order G₀) (mi : V.mem i J)
    (ms : V.mem (V.succ i) J) (P : Presentation (D₀.stages i).forcing)
    (g : Generic (D₀.stages i).forcing (PrefixFilter D₀ G₀ i))
    (R : Presentation (D₀.stages (V.succ i)).forcing)
    (bc : BaseChange V W ι) (inside : ∀ u, W.mem (ι u) H₁ ↔ u ∈ PrefixFilter D₀ G₀ i)
    (row : ∀ x, (∃ w, Valued W H₁ (ι x) w ∧ W.mem w T₁) ↔
      g.name x ∈ CoordinateFilter D₀ G₀ i g) :
    ∃ A, ContainsFilter V W ι (PrefixFilter D₀ G₀ (V.succ i)) A := by
  obtain ⟨A,a⟩ := W.cut (ι R.carrier) (push H₁ (push (ι i) (W.env T₁)))
    (fun e => (∃ r, W.mem r (e 1) ∧ Forcing.Prefix W.toSets (e 0) (e 2) r) ∧
      ∀ x, W.atPair (e 0) (e 2) x → ∃ w, Valued W (e 1) x w ∧ W.mem w (e 3))
    (by unfold Forcing.Prefix Valued ValuationTable;sets16410)
  refine ⟨A,fun z => ?_⟩
  constructor
  · intro m
    obtain ⟨ma,⟨r,mr,pr⟩,v⟩ := (a _).mp m
    obtain ⟨p,mp,rfl⟩ := (bc.members _ _).mp ma
    obtain ⟨u,pu⟩ := prefix_exists V p i
    have hp := (R.valid _).mp mp
    have sp := (initial_inclusion D₀ ms hp).2
    have e : r = ι u := unique_prefix W.laws pr (bc.prefix pu)
    subst r
    exact ⟨p,(successor_read gen mi ms P g hp pu).mpr ⟨(inside u).mp mr,
      fun d => (row _).mp (v _ ((bc.edge _ _ _).mpr (sp.at d)))⟩,rfl⟩
  rintro ⟨p,mp,rfl⟩
  have hp := (prefix_generic gen ms).valid _ mp
  have sp := (initial_inclusion D₀ ms hp).2
  obtain ⟨u,pu⟩ := prefix_exists V p i
  obtain ⟨gu,act⟩ := (successor_read gen mi ms P g hp pu).mp mp
  refine (a _).mpr ⟨(bc.mem _ _).mpr ((R.valid _).mpr hp),
    ⟨_,(inside _).mpr gu,bc.prefix pu⟩,?_⟩
  intro x h
  obtain ⟨j,y,e,k,rfl⟩ := bc.entry (x:=p) h
  have eq : j = i := bc.inject k
  subst j
  exact (row y).mpr (sp.eval e ▸ act ⟨y,e⟩)

end
end IU11121.Spectra.FreshRows
