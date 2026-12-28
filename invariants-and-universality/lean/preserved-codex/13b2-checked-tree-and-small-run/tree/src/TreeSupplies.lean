import TreeSealSyntax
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

open Fragment FirstTrace

def Acquires (W : Stock V) (A : V.obj) :=
  (∀ N, V.mem N A → ∃ Y, V.mem Y A ∧ Depot V V.omega (C V) (pres V).carrier W.Q N Y) ∧
  (∀ N a, V.mem N A → V.mem a A →
    (∃ B u, V.mem u W.Q ∧ Seal V V.omega (C V) (pres V).carrier W.Q N a B u) →
    ∃ B u, V.mem (V.ordered B u) A ∧ V.mem u W.Q ∧
      Seal V V.omega (C V) (pres V).carrier W.Q N a B u)

theorem acquire (W : Stock V) (h : Universe V k χ H)
    (p : V.mem (pres V).carrier H) (q : V.mem W.Q H) : Enough V H (Acquires W) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  let args := push V.omega (push (C V) (push (pres V).carrier (V.env W.Q)))
  obtain ⟨_,d⟩ := V.relate T H args
    (fun e => ∃ n, e 0 = V.ordered n n ∧ Depot V (e 2) (e 3) (e 4) (e 5) n (e 1)) (by
      apply D.some; apply D.both; apply D.orderedEq; apply dDepot)
  obtain ⟨_,r⟩ := V.relate T H args
    (fun e => ∃ n a b u, e 0 = V.ordered n a ∧ e 1 = V.ordered b u ∧ V.mem u (e 5) ∧
      Seal V (e 2) (e 3) (e 4) (e 5) n a b u) (by
        repeat first | apply dSeal | apply D.some | apply D.both | apply D.orderedEq | apply D.atom)
  apply ((collect t d).both (collect t r)).apply
  rintro A _ ⟨u,w⟩
  constructor
  · intro N m
    obtain ⟨Y,b⟩ := depot W N
    have y := h.subset p (depot_dense (W := W) b).1
    obtain ⟨_,l,_,v,g⟩ := u N N m m ⟨_,y,N,rfl,b⟩
    obtain rfl := (ordered_inj (M := V) v).1
    exact ⟨_,l,g⟩
  rintro N a m e ⟨B,U,k,s⟩
  obtain ⟨_,l,n,a',b,u,d,rfl,t,g⟩ := w N a m e
    ⟨_,h.ordered (h.subset q s.1.1) (h.transitive _ q _ k),N,a,B,U,rfl,rfl,k,s⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) d
  exact ⟨_,_,l,t,g⟩

def Supports (V : ZFCModel.{0}) (A : V.obj) :=
  ∀ N a q, V.mem N A → V.mem (V.ordered a q) A → Support V (pres V).carrier N a q →
    ∃ t, V.mem t A ∧ V.mem t (pres V).carrier ∧ V.atPair N q t ∧ V.sub t a

theorem supports (h : Universe V k χ H) (p : V.mem (pres V).carrier H) :
    Enough V H (Supports V) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨_,r⟩ := V.relate T H (V.env (pres V).carrier)
    (fun e => ∃ n y a q, e 0 = V.ordered n y ∧ y = V.ordered a q ∧
       V.mem (e 1) (e 2) ∧ V.atPair n q (e 1) ∧ V.sub (e 1) a) (by int16410)
  apply (collect t r).apply
  rintro A _ g n a q m d ⟨y,l,i,j⟩
  obtain ⟨_,k,_,_,_,_,v,u,c⟩ := g _ _ m d ⟨_,h.transitive _ p _ l,n,_,a,q,rfl,rfl,l,i,j⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) v
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) u
  exact ⟨_,k,c⟩

end IU13B2.Dyadic.InternalTree
