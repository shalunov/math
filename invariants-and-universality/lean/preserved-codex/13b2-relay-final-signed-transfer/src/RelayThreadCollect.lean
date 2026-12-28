import RelayRowComposite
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

theorem count_collect {R : GroundRelation V} (d : InternallyCodedRelation V R)
    (e : Nat → V.obj) (a : Count V A) :
    ∃ B, Count V B ∧ ∀ x, V.mem x A → (∃ y, R e x y) → ∃ y, V.mem y B ∧ R e x y := by
  obtain ⟨W,h⟩ := ground_internal_witness_bound (ground_transitive_cover V) d e A
  obtain ⟨X,u⟩ := V.cut A (push W e)
    (fun s => ∃ y, V.mem y (s 1) ∧ R (fun n => s (n+2)) (s 0) y) (by
      apply ZFCModel.D.some
      exact ZFCModel.D.both (ZFCModel.D.atom V 0 2) (d (fun n => n+3) 1 0))
  change ∀ x, V.mem x X ↔ V.mem x A ∧ ∃ y, V.mem y W ∧ R e x y at u
  obtain ⟨_,l⟩ := V.relate X W e (fun s => R (fun n => s (n+2)) (s 0) (s 1))
    (d (fun n => n+5) 0 1)
  change V.Rel X W _ (R e) at l
  obtain ⟨f,m,q⟩ := select l (fun _ i => ((u _).mp i).2)
  obtain ⟨B,b⟩ := V.cut W (push X (V.env f))
    (fun s => ∃ x, V.mem x (s 1) ∧ V.atPair (s 2) x (s 0)) (by int16410)
  have v (x) (i : V.mem x X) := (b _).mpr ⟨(m.2 _ i).1,x,i,(m.2 _ i).2⟩
  have t : V.Map f X B := ⟨m.1,fun _ i => ⟨v _ i,(m.2 _ i).2⟩⟩
  have o : V.Onto f X B := by
    intro _ i
    obtain ⟨_,_,j,k⟩ := (b _).mp i
    exact ⟨_,j,map_at m k⟩
  have c : V.sub X A := fun _ i => ((u _).mp i).1
  refine ⟨B,ZFCModel.trans (size_of_range t o) (ZFCModel.trans (sub_bound c) a),?_⟩
  intro x i j
  have y := (u _).mpr ⟨i,h x i j⟩
  exact ⟨_,v _ y,q _ y⟩

end IU13B2.Dyadic.InternalTree.Loom
