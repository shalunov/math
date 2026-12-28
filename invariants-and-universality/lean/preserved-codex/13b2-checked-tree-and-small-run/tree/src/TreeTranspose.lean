import TreeAllNames
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open Fragment FirstTrace IU11121.Forcing IU11121.Extension
variable {forms : List Formula}

def Flips (W : Stock V) (A : V.obj) :=
  ∀ D, V.mem D A → ∃ N, V.mem N A ∧
    ∀ a t, V.mem a W.Q → Valid V t → (V.atPair N a t ↔ V.atPair D t a)

theorem flips (W : Stock V) (h : Universe V k χ H) (p : V.mem (pres V).carrier H)
    (q : V.mem W.Q H) : Enough V H (Flips W) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨_,r⟩ := V.relate T H (push W.Q (V.env (pres V).carrier))
    (fun e => ∃ D, e 0 = V.ordered D D ∧ ∀ a t, V.mem a (e 2) → V.mem t (e 3) →
      (V.atPair (e 1) a t ↔ V.atPair D t a)) (by int16410)
  apply (collect t r).apply
  intro A _ g D m
  obtain ⟨N,n⟩ := V.relate W.Q (pres V).carrier (V.env D)
    (fun e => V.atPair (e 2) (e 1) (e 0)) (by int16410)
  obtain ⟨_,l⟩ := V.cartesian W.Q (pres V).carrier
  have y := h.subset (small_product h q p l) (Y := N) (fun _ i => (l _).mpr (n.1 _ i))
  obtain ⟨_,w,_,e,s⟩ := g _ _ m m ⟨_,y,D,rfl,n.2⟩
  obtain rfl := (ordered_inj (M := V) e).1
  exact ⟨_,w,fun a t b j => s a t b (((pres V).valid _).mpr j)⟩

def DenseTriples (W : Stock V) (D : V.obj) :=
  (∀ y, V.mem y D → Triple W y) ∧
    ∀ x, Triple W x → ∃ y, V.mem y D ∧ Refines (tripleOrder W) y x

def Direct (W : Stock V) (A a : V.obj) :=
  Triple W a ∧ ∀ D, V.mem D A → DenseTriples W D →
    ∀ z, Refines (tripleOrder W) z a →
      ∃ y, V.mem y A ∧ V.mem y D ∧
        ∃ r, Refines (tripleOrder W) r z ∧ Refines (tripleOrder W) r y

theorem flat (m : Triple W (V.ordered t (V.ordered s J)))
    (n : Triple W (V.ordered p (V.ordered s K))) (d : V.sub p t) :
    ∃ z, Refines (tripleOrder W) z (V.ordered t (V.ordered s J)) ∧
      Refines (tripleOrder W) z (V.ordered p (V.ordered s K)) := by
  let L := V.sUnion (V.pair J K)
  obtain ⟨a,b,c⟩ := (triple_iff _ _ _ _).mp m
  obtain ⟨_,y,u⟩ := (triple_iff _ _ _ _).mp n
  have l : Triple W (V.ordered t (V.ordered s L)) := by
    apply (triple_iff _ _ _ _).mpr
    refine ⟨a,⟨b.1,merge_family W.handsets b.2.1 y.2.1,b.2.2⟩,?_⟩
    intro x r
    rcases (union_iff _ _ _ _).mp r with j|k
    · exact c _ j
    obtain ⟨_,h⟩ := u _ k
    exact ⟨_,d _ h⟩
  have side {r I} (w : Triple W (V.ordered r (V.ordered s I))) (v : V.sub r t) (j : V.sub I L) :
      Refines (tripleOrder W) (V.ordered t (V.ordered s L)) (V.ordered r (V.ordered s I)) := by
    refine ⟨l,w,(Cross.step_simple _ _ _ _ _).mpr
      ⟨v,(edge_pair _ _ _ _ _ _ _ _).mpr ⟨refl s,j,?_⟩⟩⟩
    intro x b
    obtain ⟨_,q⟩ := ((triple_iff _ _ _ _).mp l).2.2 _ (j _ b)
    exact ⟨_,(inputs a q).2,q,fun _ _ no _ m k => (no ⟨_,m,k⟩).elim⟩
  exact ⟨_,side m (refl t) (fun _ w => (union_iff _ _ _ _).mpr (.inl w)),
    side n d (fun _ w => (union_iff _ _ _ _).mpr (.inr w))⟩

end IU13B2.Dyadic.InternalTree
