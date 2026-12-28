import ShuttleNameHeight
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

open IU13B1.Large

theorem old_heights (M : Presentation O) (g : Generic O G)
    {a : (extension M g).obj} (u : (extension M g).Ordinal a) :
    ∃ γ, V.Ordinal γ ∧ (checkInclusion M g).j γ = a := by
  let e := checkInclusion M g
  let E := extension M g
  obtain ⟨x,rfl⟩ := as_name g a
  obtain ⟨α,v⟩ := rank_total V x
  obtain ⟨H,w⟩ := levels.exists_of_ordinal v.1
  have i := v.upper v.1 w (refl _)
  have t := w.trans v.1 (at_top _ _)
  have l : E.isTrans (e.j (V.app H α)) := by
    intro y q z d
    obtain ⟨_,a,rfl⟩ := (e.members _ _).mp q
    obtain ⟨_,b,rfl⟩ := (e.members _ _).mp d
    exact (e.mem _ _).mpr (t _ a _ b)
  obtain ⟨_,f,b⟩ := Read.evaluate l (filterObj M g)
  have eq : E.app f (e.j x) = g.name x := ((interprets _ _ _).choose_spec _ _ _
    b ((e.mem _ _).mpr i)).trans (interpret_name M g x)
  have z := translated_level e v.1 w i b (eq.symm ▸ u)
  rw [eq] at z
  obtain ⟨γ,y,p⟩ := (e.members _ _).mp z
  exact ⟨γ,ord_mem v.1 y,p⟩

theorem decoded_parameter (M : Presentation O) (g : Generic O G)
    (φ₀ : SilverLanguage.Formula (Fin 2)) (h : silverHolds V (silverEvery φ₀))
    (x a : (extension M g).obj) (o : (extension M g).Ordinal a) :
    let E := extension M g
    let j := checkInclusion M g
    ∃ τ γ α β₀ B s, g.name τ = x ∧ V.Ordinal γ ∧ j.j γ = a ∧
      signedGround M φ₀ τ γ α β₀ B s ∧
      readsBundle E (j.j α) (j.j B) (j.j M.carrier) (j.j M.edges) (j.j τ) a ∧
      ∀ P L N δ, readsBundle E (j.j α) (j.j B) P L N δ →
        P = j.j M.carrier ∧ L = j.j M.edges ∧ δ = a ∧ N = j.j τ ∧
        interpret E (filterObj M g) N = x := by
  intro E j
  obtain ⟨τ,rfl⟩ := as_name g x
  obtain ⟨γ,z,rfl⟩ := old_heights M g o
  obtain ⟨_,_,_,_,b⟩ := ground_name M φ₀ h τ γ
  exact ⟨τ,γ,_,_,_,_,rfl,z,rfl,b,ground_read M φ₀ b g⟩

end IU13B2.Dyadic.InternalTree.Loom
