import ShuttleSignedProjection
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

theorem count_restrict (m : V.Map f X Y) (l : V.sub A X)
    (d : ∀ x, V.mem x A → V.mem (V.app f x) B) :
    ∃ g, V.Map g A B ∧ ∀ x, V.mem x A → V.app g x = V.app f x := by
  obtain ⟨R,r⟩ := V.relate A B (V.env f) (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
  obtain ⟨g,n,c⟩ := select r (fun x a => ⟨_,d x a,(m.2 _ (l _ a)).2⟩)
  exact ⟨g,n,fun _ a => (map_at m (c _ a)).symm⟩

theorem covered_small (e : Inclusion V E) (o : e.j V.omegaOne = E.omegaOne)
    (m : V.AtMost X V.omegaOne) {S : E.obj} (c : Count E S) (a : E.sub S (e.j X)) :
    ∃ A, V.sub A X ∧ Count V A ∧ E.sub S (e.j A) := by
  obtain ⟨f,h,v⟩ := m
  obtain ⟨g,t,r⟩ := count_restrict (lift_map e h) a
    (fun _ x => ((lift_map e h).2 _ (a _ x)).1)
  obtain ⟨I,d⟩ := image_graph t
  obtain ⟨i,u,w⟩ := d c
  rw [o] at i
  obtain ⟨b,l,p⟩ := first_bound i u
  rw [←o] at l
  obtain ⟨b',y,rfl⟩ := (e.members _ _).mp l
  obtain ⟨A,n⟩ := V.cut X (push f (V.env b')) (fun s =>
    ∃ z, V.atPair (s 1) (s 0) z ∧ V.mem z (s 2)) (by int16410)
  change ∀ x, V.mem x A ↔ V.mem x X ∧ ∃ z, V.atPair f x z ∧ V.mem z b' at n
  have s : V.sub A X := fun _ j => ((n _).mp j).1
  have b (x) (j : V.mem x A) : V.mem (V.app f x) b' := by
    obtain ⟨_,_,m,q⟩ := (n _).mp j
    rw [map_at h m]
    exact q
  obtain ⟨k,m,z⟩ := count_restrict h s b
  have v' : V.InjOn k A := by
    intro x y i j e
    rw [z _ i,z _ j] at e
    exact v _ _ (s _ i) (s _ j) e
  refine ⟨A,s,ZFCModel.trans ⟨k,m,v'⟩ (below_one y),?_⟩
  intro x j
  obtain ⟨x,i,rfl⟩ := (e.members _ _).mp (a _ j)
  have y := p _ ((w _).mpr ⟨_,j,r _ j⟩)
  rw [lift_app e h i,e.mem] at y
  exact (e.mem _ _).mpr ((n _).mpr ⟨i,_,(h.2 _ i).2,y⟩)

end IU13B2.Dyadic.InternalTree.Loom
