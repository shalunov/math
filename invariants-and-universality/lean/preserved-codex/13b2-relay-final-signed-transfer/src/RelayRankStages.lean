import RelayRankPaths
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

variable {Λ : V.obj → V.obj → Prop}

theorem arrived_start (V : ZFCModel.{0}) (Λ : V.obj → V.obj → Prop) (S : V.obj) :
    ∃ X, arrived V Λ S V.omega V.empty V.empty X := by
  obtain ⟨X,h,m⟩ := bank_above V S
  refine ⟨X,V.adjoin V.empty (V.ordered V.empty X),
    (add_edge V _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩
  intro i Y p
  obtain ⟨rfl,rfl⟩ := ((add_edge V _ _ _ _ _).mp p).resolve_left (V.laws.empty_spec _)
  exact ⟨h,.inl ⟨rfl,m⟩⟩

theorem arrived.next (p : arrived V Λ S V.omega V.empty n X) (m : V.mem n V.omega)
    (q : bankLevel V Y) (w : Λ X Y) :
    arrived V Λ S V.omega V.empty (V.succ n) Y := by
  obtain ⟨F,t,d⟩ := p
  refine ⟨V.adjoin F (V.ordered (V.succ n) Y),(add_edge V _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩
  intro i Z v
  have l (i z) (u : V.atPair F i z) := (add_edge V F (V.succ n) Y i z).mpr (.inl u)
  rcases (add_edge V _ _ _ _ _).mp v with b|⟨rfl,rfl⟩
  · obtain ⟨o,r⟩ := d i Z b
    refine ⟨o,r.imp_right ?_⟩
    rintro ⟨j,U,k,a',b',g'⟩
    exact ⟨j,U,k,a',l _ _ b',g'⟩
  exact ⟨q,.inr ⟨n,X,m,rfl,l _ _ t,w⟩⟩

theorem arrived_all (w : stepCoded V Λ) (t : ∀ X, ∃ Y, bankLevel V Y ∧ Λ X Y)
    (S : V.obj) (m : V.mem n V.omega) : ∃ X, arrived V Λ S V.omega V.empty n X := by
  obtain ⟨B,r⟩ := V.cut V.omega (push S (push V.omega (V.env V.empty)))
    (fun s => ¬ ∃ X, arrived V Λ (s 1) (s 2) (s 3) (s 0) X)
    ((D.some (R := fun s X => arrived V Λ (s 1) (s 2) (s 3) (s 0) X)
      (arrived_def w 2 3 4 1 0)).neg)
  change ∀ n, V.mem n B ↔ V.mem n V.omega ∧ ¬ ∃ X, arrived V Λ S V.omega V.empty n X at r
  by_contra no
  obtain ⟨i,h,l⟩ := V.laws.foundation B (nonempty_set ((r n).mpr ⟨m,no⟩))
  obtain ⟨k,b⟩ := (r _).mp h
  rcases omega_split k with rfl|⟨j,e,rfl⟩
  · exact b (arrived_start V Λ S)
  obtain ⟨X,p⟩ := Classical.byContradiction fun a =>
    l j ((V.mem_succ j _).mpr (.inr rfl)) ((r j).mpr ⟨e,a⟩)
  obtain ⟨Y,y,d⟩ := t X
  exact b ⟨Y,p.next e y d⟩

end IU13B2.Dyadic.InternalTree.Loom
