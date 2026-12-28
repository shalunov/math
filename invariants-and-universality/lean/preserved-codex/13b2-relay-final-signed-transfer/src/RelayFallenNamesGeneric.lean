import RelayFallenNamesEvaluate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

open IU11121.Hull

theorem labelSupply.evaluate_filter (t : V.isTrans U) (i : V.mem N U)
    (h : genericLabel V P N) (w : LocalFilter V P L U (SetOf V B)) :
    interpret V B N = B := by
  have k (p u) (m : V.mem p B) (e : V.atPair N u p) : interpret V B u = p :=
    evaluate_checked t (w.inside _ m).1 (Fragment.components t (t _ i _ e)).1
      (h.2 _ _ e) m (w.inside _ m).2
  apply V.laws.ext
  intro p
  rw [Rise.interpret_iff]
  constructor
  · rintro ⟨u,⟨q,m,e⟩,rfl⟩
    rw [k _ _ m e]
    exact m
  intro m
  obtain ⟨u,e⟩ := h.1 p (w.inside _ m).2
  exact ⟨u,⟨p,m,e⟩,k _ _ m e⟩

theorem full_valuation (t : V.isTrans U) (B : V.obj) :
    ∃ Y, V.isTrans Y ∧ entireRange V U B Y := by
  obtain ⟨R,g,v⟩ := Read.evaluate t B
  obtain ⟨Y,z⟩ := V.cut R (push U (V.env g))
    (fun s => ∃ i, V.mem i (s 1) ∧ V.atPair (s 2) i (s 0)) (by int16410)
  change ∀ y, V.mem y Y ↔ V.mem y R ∧ ∃ i, V.mem i U ∧ V.atPair g i y at z
  have k (i) (j : V.mem i U) : V.app g i = interpret V B i :=
    (interprets _ _ _).choose_spec _ _ _ v j
  have a : entireRange V U B Y := by
    intro y
    rw [z]
    constructor
    · rintro ⟨_,i,j,m⟩
      exact ⟨i,j,(k _ j).symm.trans (map_at v.map m)⟩
    rintro ⟨i,j,rfl⟩
    rw [←k _ j]
    exact ⟨(v.map.2 _ j).1,i,j,(v.map.2 _ j).2⟩
  refine ⟨Y,?_,a⟩
  intro y m x n
  obtain ⟨i,j,rfl⟩ := (a _).mp m
  obtain ⟨p,⟨_,_,l⟩,b⟩ := (Rise.interpret_iff _ _ _ _).mp n
  exact (a _).mpr ⟨p,(Fragment.components t (t _ j _ l)).1,b⟩

end IU13B2.Dyadic.InternalTree.Loom
