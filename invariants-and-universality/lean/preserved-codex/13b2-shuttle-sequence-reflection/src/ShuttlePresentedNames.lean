import ShuttleOntoNames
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

theorem presented_tower (M : Presentation O) (g : Generic O G)
    {O' O'' : IU11121.Forcing.Order (extension M g).toSets}
    {I' I'' : Set (extension M g).obj}
    (N : Presentation O') (h : Generic O' I') (U : Presentation O'') (k : Generic O'' I'')
    (d : SameExtension N h U k) (φ₀ : SilverLanguage.Formula (Fin 2))
    (h₀ : silverHolds V (silverEvery φ₀)) :
    let j := checkInclusion M g
    let E := extension U k
    let l := checkInclusion U k
    ∃ H, (∀ z, E.mem z H ↔ ∃ p ∈ I', l.j p = z) ∧
      readAll M φ₀ E (fun x => l.j (j.j x)) (l.j (filterObj M g)) H
        (l.j N.carrier) (l.j N.edges) := by
  intro j E l
  obtain ⟨i,t,b,_,_⟩ := d
  refine ⟨i.j (filterObj N h),?_,?_⟩
  · intro z
    refine (i.members _ _).trans ?_
    constructor
    · rintro ⟨y,q,rfl⟩
      obtain ⟨p,u,rfl⟩ := (filter_mem N h y).mp q
      exact ⟨p,u,(b p).symm⟩
    · rintro ⟨p,u,rfl⟩
      exact ⟨_,(in_filter N h p).mpr u,b p⟩
  have z := transfer_tower M g N h φ₀ h₀ i t
  simpa only [b,b (filterObj M g)] using z

end IU13B2.Dyadic.InternalTree.Loom
