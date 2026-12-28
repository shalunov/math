import RelayForkDense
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

def listedAt (V : ZFCModel.{0}) (A R J : V.obj) (I : Set V.obj) :=
  {p | V.mem p A ∧ V.mem p R ∧ ∀ i, V.mem i A → V.mem i J →
    ∀ x, Bank13B2.Prefix V p i x → x ∈ I}

theorem local_prior
    (sys : System V P L T D₀ φ ψ) (o : V.Ordinal J) (t : V.sub J V.omegaTwo)
    (lim : NoLast V J) (r : Cut V P J R)
    (w : Reindex V P L k χ H A U f D forms)
    (j : V.mem J A) (z : V.mem R A) (l : ∀ φ ∈ asks ciSupportFork, φ ∈ forms)
    (g : LocalFilter V R L A I) :
    listedAt V A R J I = I := by
  ext p
  constructor
  · rintro ⟨m,n,h⟩
    obtain ⟨X,x,s⟩ := old_support_fork w.pick.1.c w.high l j z w.pick.1.oldOrder m
    obtain ⟨q,v,_,i⟩ := g.meets X x (support_fork_dense sys o t lim r n s)
    rcases ((s _).mp i).2 with a|⟨a,y,_,_,_,_,b,rfl,k,no⟩
    · exact g.weak _ v _ m n a
    have a₀ := w.basic.2.2.1 _ _ ((r _).mp n).1 m b
    obtain ⟨_,u,b',t'⟩ := g.directed _ v _ (h _ (w.basic.2.2.2.1 _ (t _ y) a₀) (lim _ y) _ k)
    exact (no ⟨_,(g.inside _ u).2,b',t'⟩).elim
  intro h
  obtain ⟨m,n⟩ := g.inside _ h
  refine ⟨m,n,?_⟩
  intro a a₀ i x b
  obtain ⟨i₀,e,_⟩ := sys.iter.projections.restrict _ (t _ i) _ _ ((r _).mp n).1 b
  exact g.weak _ h _ (w.basic.2.2.2.2.2.1 _ _ _ m a₀ b)
    ((r _).mpr ⟨i₀,fun _ u => o.1 _ i _ (prefix_early b _ u)⟩) e

end IU13B2.Dyadic.InternalTree.Loom
