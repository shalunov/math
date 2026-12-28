import IU11121RowsInternalBoard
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

structure Visible (d : MeasuredIteration V Z J) (G : Set V.obj) (i : V.obj) (G' : Set V.obj) : Prop where
  sub : G' ⊆ G
  prior : PrefixFilter d G i ⊆ G'
  rows : ∀ p ∈ G, Dom V.toSets p i → ∃ q ∈ G', V.atPair q i (V.app p i)

theorem visible_all [Countable V.obj] (gen : Generic D₀.order G₀) (mi : V.mem i J) :
    Visible D₀ G₀ i G₀ := by
  refine ⟨fun _ m => m,?_,fun p m d => ⟨p,m,(show Supported V J p from
    (gen.valid _ m).1.1).at d⟩⟩
  intro p m
  exact prefix_inclusion gen mi (initial_inclusion D₀ mi ((prefix_generic gen mi).valid _ m)).1 m

theorem visible_earlier [Countable V.obj] (gen : Generic D₀.order G₀) (mj : V.mem j J)
    (ij : V.mem i j) : Visible D₀ G₀ i (PrefixFilter D₀ G₀ j) := by
  have mi := D₀.ord.1 _ mj _ ij
  refine ⟨(visible_all gen mj).prior,?_,?_⟩
  · intro p m
    obtain ⟨hp,sp⟩ := initial_inclusion D₀ mi ((prefix_generic gen mi).valid _ m)
    exact (prefix_equiv gen mj hp (fun _ d => (ord_mem D₀.ord mj).1 _ ij _ (sp.dom d))).mpr
      ((visible_all gen mi).prior m)
  intro p m d
  obtain ⟨q,pq⟩ := prefix_exists V p j
  have s : Supported V J p := (gen.valid _ m).1.1
  exact ⟨q,prefix_in gen mj m pq,(prefix_at pq).mpr ⟨s.at d,ij⟩⟩

theorem Visible.filter [Countable V.obj] (gen : Generic D₀.order G₀) (mi : V.mem i J)
    (book : ScaleBook D₀) (view : Visible D₀ G₀ i G')
    (bc : BaseChange V W ι) (inside : ContainsFilter V W ι G' H₁) :
    AtFilter W H₁ (ι book.conditions) (ι i) U₃ ↔
      ContainsFilter V W ι (PrefixFilter D₀ G₀ i) U₃ := by
  let P := book.table.code i mi
  have eq (u) : W.mem u H₁ ∧ W.mem u (ι P.carrier) ↔
      ∃ p ∈ PrefixFilter D₀ G₀ i, ι p = u := by
    constructor
    · rintro ⟨m,k⟩
      obtain ⟨p,v,rfl⟩ := (bc.members _ _).mp k
      obtain ⟨hp,sp⟩ := initial_inclusion D₀ mi ((P.valid _).mp v)
      exact ⟨p,(prefix_equiv gen mi hp (fun _ d => sp.dom d)).mpr (view.sub ((inside.read bc _).mp m)),rfl⟩
    rintro ⟨p,mp,rfl⟩
    have hp := (prefix_generic gen mi).valid _ mp
    exact ⟨(inside.read bc _).mpr (view.prior mp),(bc.mem _ _).mpr ((P.valid _).mpr hp)⟩
  constructor
  · rintro ⟨A,e,h⟩
    obtain ⟨j,a,k,r,rfl⟩ := bc.entry e
    obtain rfl := bc.inject r
    obtain rfl := (book.table.conditions _ mi _).mp k
    exact fun _ => (h _).trans (eq _)
  exact fun h => ⟨ι P.carrier,(bc.edge _ _ _).mpr ((book.table.conditions _ mi _).mpr rfl),
    fun _ => (h _).trans (eq _).symm⟩

theorem locate_filter (mi : V.mem i J) (book : ScaleBook D₀) (bc : BaseChange V W ι) (H₁ : W.obj) :
    ∃ U, AtFilter W H₁ (ι book.conditions) (ι i) U := by
  obtain ⟨U,rd⟩ := intersection W.laws H₁ (ι (book.table.code i mi).carrier)
  exact ⟨U,_,(bc.edge _ _ _).mpr ((book.table.conditions _ mi _).mpr rfl),rd⟩

end
end IU11121.Spectra.FreshRows
