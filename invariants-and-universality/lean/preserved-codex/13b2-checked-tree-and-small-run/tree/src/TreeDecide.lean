import TreeDown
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

open FirstTrace

def Support (V : ZFCModel.{0}) (P N a q : V.obj) :=
  ∃ t, V.mem t P ∧ V.atPair N q t ∧ V.sub t a

def StemAt (V : ZFCModel.{0}) (s q : V.obj) := ∃ K, q = V.ordered s K

def Resolved (V : ZFCModel.{0}) (P Q N s a : V.obj) :=
  (∃ q, V.mem q Q ∧ StemAt V s q ∧ Support V P N a q) ∨
  (∀ q, V.mem q Q → StemAt V s q → ∀ t, V.mem t P → V.atPair N q t → Clash V a t)

theorem dResolved (V : ZFCModel.{0}) (P Q N s a : Nat) :
    V.D (fun e => Resolved V (e P) (e Q) (e N) (e s) (e a)) := by
  unfold Resolved StemAt Support Clash Witness
  int16410

def Cone (V : ZFCModel.{0}) (P Q N s B : V.obj) :=
  ∀ a, V.mem a B ↔ V.mem a P ∧ Resolved V P Q N s a

theorem cone (V : ZFCModel.{0}) (P Q N s : V.obj) : ∃ B, Cone V P Q N s B := by
  obtain ⟨B,b⟩ := V.cut P (push P (push Q (push N (V.env s))))
    (fun e => Resolved V (e 1) (e 2) (e 3) (e 4) (e 0)) (dResolved V 1 2 3 4 0)
  exact ⟨B,b⟩

theorem resolve_dense (e : Cone V (pres V).carrier Q N s B) :
    DenseIn V (pres V).carrier B := by
  refine ⟨fun _ r => ((e _).mp r).1,?_⟩
  intro p m
  by_cases b : ∀ q, V.mem q Q → StemAt V s q → ∀ t, V.mem t (pres V).carrier →
      V.atPair N q t → Clash V p t
  · exact ⟨_,(e _).mpr ⟨m,.inr b⟩,fun _ r => r⟩
  push Not at b
  obtain ⟨q,h,k,t,u,w,d⟩ := b
  obtain ⟨v,l,r⟩ := graph_union (((pres V).valid _).mp m) (((pres V).valid _).mp u) d
  exact ⟨_,(e _).mpr ⟨((pres V).valid _).mpr v,.inl ⟨q,h,k,t,u,w,r.2.2⟩⟩,l.2.2⟩

theorem strengthen (e : Resolved V P Q N s a) (h : V.sub a b) : Resolved V P Q N s b := by
  rcases e with ⟨q,u,z,t,m,p,r⟩|e
  · exact .inl ⟨_,u,z,t,m,p,down r h⟩
  right
  intro q u z t m p
  obtain ⟨x,y,v,l,d,n⟩ := e _ u z _ m p
  exact ⟨x,y,v,h _ l,d,n⟩

end IU13B2.Dyadic.InternalTree
