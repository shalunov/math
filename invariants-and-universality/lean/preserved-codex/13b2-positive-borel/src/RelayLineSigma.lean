import RelayLineExtend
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

def basedSigma (V : ZFCModel.{0}) (X S : V.obj) := sigmaOn V X S ∧ V.mem V.empty S

theorem sigmaOn.unite (s : sigmaOn V X S) (m : V.Map f V.omega S) :
    ∃ U, UnionOf V f U := by
  obtain ⟨U,h⟩ := V.cut X (push V.omega (V.env f))
    (fun t => ∃ n A, V.mem n (t 1) ∧ V.atPair (t 2) n A ∧ V.mem (t 0) A) (by int16410)
  change ∀ x, V.mem x U ↔ V.mem x X ∧ ∃ n A, V.mem n V.omega ∧ V.atPair f n A ∧ V.mem x A at h
  refine ⟨U,?_⟩
  intro x
  rw [h]
  constructor
  · rintro ⟨_,n,_,q,a,t⟩
    exact ⟨_,q,by rw [map_at m a]; exact t⟩
  rintro ⟨n,q,t⟩
  exact ⟨(V.laws.power_spec _ _).mp (s.sets _ (m.2 _ q).1) _ t,_,_,q,(m.2 _ q).2,t⟩

theorem noSplit.swapOn (h : noSplit V S f U X) (s : basedSigma V B₀ S)
    (m : V.Map f (C V) B₀) (b : V.sub U (C V)) : noSplit V S f X U := by
  rintro ⟨B,k,r,q⟩
  obtain ⟨Y,y⟩ := V.cut B₀ (V.env B) (fun a => ¬V.mem (a 0) (a 1)) (by int16410)
  change ∀ z, V.mem z Y ↔ V.mem z B₀ ∧ ¬V.mem z B at y
  exact h ⟨_,s.1.complement _ _ k y,fun _ _ i a => (y _).mpr ⟨(map_at m a) ▸ (m.2 _ (b _ i)).1,q _ _ i a⟩,
    fun _ _ i a t => ((y _).mp t).2 (r _ _ i a)⟩

theorem noSplit.nonemptyOn (h : noSplit V S f U X) (s : basedSigma V B₀ S) : ∃ x, V.mem x U := by
  by_contra! e
  exact h ⟨_,s.2,fun _ _ t => (e _ t).elim,fun _ _ _ _ => V.laws.empty_spec _⟩

theorem noSplit.chooseOn {P : V.obj → V.obj → Prop} (h : noSplit V S f U X) (s : basedSigma V B₀ S)
    (d : V.Rel V.omega U R P) (u : ∀ x, V.mem x U → ∃ j, V.mem j V.omega ∧ P j x) :
    ∃ j Y, V.mem j V.omega ∧ noSplit V S f Y X ∧ V.sub Y U ∧ ∀ x, V.mem x Y → P j x := by
  by_contra e
  obtain ⟨_,q⟩ := V.relate V.omega S (push R (push U (push X (V.env f))))
    (fun k => (∀ x y, V.mem x (k 3) → V.atPair (k 2) (k 0) x → V.atPair (k 5) x y → V.mem y (k 1)) ∧
      ∀ x y, V.mem x (k 4) → V.atPair (k 5) x y → ¬V.mem y (k 1)) (by int16410)
  change V.Rel V.omega S _ (fun j B => (∀ x y, V.mem x U → V.atPair R j x →
    V.atPair f x y → V.mem y B) ∧ ∀ x y, V.mem x X → V.atPair f x y → ¬V.mem y B) at q
  obtain ⟨g,m,w⟩ := select q (by
    intro j b
    obtain ⟨Y,k⟩ := V.cut U (push R (V.env j))
      (fun l => V.atPair (l 1) (l 2) (l 0)) (by int16410)
    have z : ¬noSplit V S f Y X := fun a =>
      e ⟨j,Y,b,a,fun _ p => ((k _).mp p).1,fun _ p =>
        (d.2 _ _ b ((k _).mp p).1).mp ((k _).mp p).2⟩
    obtain ⟨B,t,p,r⟩ := not_not.mp z
    exact ⟨B,t,fun _ _ a v => p _ _ ((k _).mpr ⟨a,v⟩),r⟩)
  obtain ⟨B,k⟩ := s.1.unite m
  refine h ⟨_,s.1.gather _ _ m k,?_,?_⟩
  · intro x y a c
    obtain ⟨j,b,t⟩ := u _ a
    exact (k _).mpr ⟨j,b,(w _ b).1 _ _ a ((d.2 _ _ b a).mpr t) c⟩
  intro x y a c t
  obtain ⟨j,b,z⟩ := (k _).mp t
  exact (w _ b).2 _ _ a c z

end IU13B2.Dyadic.InternalTree.Loom
