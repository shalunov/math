import RelayInternalRealization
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

def downwardClosed (V : ZFCModel.{0}) (π r D : V.obj) :=
  V.mem D (C V) ∧
    (∀ i j, V.mem i D → V.mem j V.omega → sameEntry V π r j i → V.mem j D) ∧
    (∀ i j, V.mem i D → V.mem j V.omega → Bit V π r j i → V.mem j D)

theorem Diagram.down (b : Diagram V π Y d r) (t : V.isTrans U) (c : inColumn V d Y U D) :
    downwardClosed V π r D := by
  refine ⟨(V.laws.power_spec _ _).mpr (fun _ i => ((c.2 _).mp i).1),?_,?_⟩
  · intro i j m n h
    obtain ⟨a,k⟩ := (c.2 _).mp m
    exact (c.2 _).mpr ⟨n,by rwa [(b.eq_iff n a).mp h]⟩
  intro i j m n h
  obtain ⟨a,k⟩ := (c.2 _).mp m
  exact (c.2 _).mpr ⟨n,t _ k _ ((b.bit _ _ n a).mp h)⟩

theorem Diagram.subdomain (b : Diagram V π Y d r) (k : downwardClosed V π r D) :
    ∃ U, V.isTrans U ∧ Count V U ∧ inColumn V d Y U D := by
  obtain ⟨U,h⟩ := V.cut Y (push d (V.env D))
    (fun s => ∃ i, V.mem i (s 2) ∧ V.atPair (s 1) i (s 0)) (by int16410)
  change ∀ x, V.mem x U ↔ V.mem x Y ∧ ∃ i, V.mem i D ∧ V.atPair d i x at h
  have s := (V.laws.power_spec _ _).mp k.1
  have u : V.sub U Y := fun _ a => ((h _).mp a).1
  have v (i) (j : V.mem i D) : V.mem (V.app d i) U :=
    (h _).mpr ⟨(b.list.2 _ (s _ j)).1,_,j,(b.list.2 _ (s _ j)).2⟩
  refine ⟨U,?_,ZFCModel.trans (sub_bound u) (size_of_range b.list b.onto),u,?_⟩
  · intro x m y n
    obtain ⟨_,i,a,p⟩ := (h _).mp m
    obtain ⟨j,t,rfl⟩ := b.onto _ (b.transitive _ (u _ m) _ n)
    rw [←map_at b.list p] at n
    exact v _ (k.2.2 _ _ a t ((b.bit _ _ t (s _ a)).mpr n))
  intro i
  refine ⟨fun j => ⟨s _ j,v _ j⟩,?_⟩
  rintro ⟨m,n⟩
  obtain ⟨_,j,a,e⟩ := (h _).mp n
  exact k.2.1 _ _ a m ((b.eq_iff m (s _ a)).mpr (map_at b.list e).symm)

end IU13B2.Dyadic.InternalTree.Loom
