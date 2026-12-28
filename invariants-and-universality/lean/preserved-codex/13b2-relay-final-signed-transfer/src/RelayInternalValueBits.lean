import RelayInternalValuation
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

theorem Diagram.valueBits (b : Diagram V π Y d r) (g : Grid V π)
    (h : V.isTrans U) (F : V.obj) :
    ∃ c, V.mem c (C V) ∧ ∀ i j, V.mem i V.omega → V.mem j V.omega → V.mem (V.app d i) U →
      (Bit V π c i j ↔ interpret V F (V.app d i) = V.app d j) := by
  obtain ⟨R,v,k⟩ := Read.evaluate h F
  obtain ⟨c,a⟩ := V.cut V.omega (push π (push d (V.env v)))
    (fun s => ∃ i j x y, Address V (s 1) i j (s 0) ∧ V.atPair (s 2) i x ∧
      V.atPair (s 2) j y ∧ V.atPair (s 3) x y) (by unfold Address; int16410)
  change ∀ z, V.mem z c ↔ V.mem z V.omega ∧ ∃ i j x y, Address V π i j z ∧
    V.atPair d i x ∧ V.atPair d j y ∧ V.atPair v x y at a
  refine ⟨c,(V.laws.power_spec _ _).mpr (fun _ j => ((a _).mp j).1),?_⟩
  intro i j m n u
  have e : V.app v (V.app d i) = interpret V F (V.app d i) :=
    (interprets _ _ _).choose_spec _ _ _ k u
  rw [←e]
  constructor
  · rintro ⟨q,y,w⟩
    obtain ⟨_,_,_,_,_,t,o,p,l⟩ := (a _).mp y
    obtain ⟨rfl,rfl⟩ := g.unique w t
    rw [map_at b.list o,map_at b.list p]
    exact map_at k.map l
  intro z
  obtain ⟨q,y,w⟩ := g.total m n
  exact ⟨q,(a _).mpr ⟨y,_,_,_,_,w,(b.list.2 _ m).2,(b.list.2 _ n).2,by
    rw [←z]; exact (k.map.2 _ u).2⟩,w⟩

theorem Diagram.write_table (b : Diagram V π Y d r) (g : Grid V π) (h : V.isTrans U)
    (k : inColumn V d Y U D) (a : V.mem B V.omega) (v : entireRange V U (V.app d B) Y) :
    ∃ c, valueTable V π r D B c := by
  obtain ⟨c,m,t⟩ := b.valueBits g h (V.app d B)
  have p (i) (j : V.mem i D) := (k.2 _).mp j
  have e (i j) (u : V.mem i D) (w : V.mem j V.omega) := t i j (p _ u).1 w (p _ u).2
  refine ⟨c,m,?_,?_,?_,?_⟩
  · intro i j
    obtain ⟨y,l,z⟩ := b.onto _ ((v _).mpr ⟨_,(p _ j).2,rfl⟩)
    exact ⟨y,l,(e _ _ j l).mpr z.symm⟩
  · intro j u
    obtain ⟨x,l,z⟩ := (v _).mp (b.list.2 _ u).1
    obtain ⟨i,n,rfl⟩ := b.onto _ (k.1 _ l)
    have d₀ := (k.2 _).mpr ⟨n,l⟩
    exact ⟨i,d₀,(e _ _ d₀ u).mpr z⟩
  · intro i i' j j' u u' w w' s t₀ t₁
    rw [b.eq_iff w w',←(e _ _ u w).mp t₀,←(e _ _ u' w').mp t₁,
      (b.eq_iff (p _ u).1 (p _ u').1).mp s]
  intro i j u w z l n
  rw [b.bit _ _ n w,←(e _ _ u w).mp z,Rise.interpret_iff]
  constructor
  · rintro ⟨x,l',q⟩
    have m₀ := Read.stays h (p _ u).2 l'
    obtain ⟨y,k₀,rfl⟩ := b.onto _ (k.1 _ m₀)
    have t₀ := (k.2 _).mpr ⟨k₀,m₀⟩
    exact ⟨y,t₀,(b.live a (p _ u).1 k₀).mpr l',(e _ _ t₀ n).mpr q⟩
  rintro ⟨y,s,o,z₀⟩
  exact ⟨_,(b.live a (p _ u).1 (p _ s).1).mp o,(e _ _ s n).mp z₀⟩

end IU13B2.Dyadic.InternalTree.Loom
