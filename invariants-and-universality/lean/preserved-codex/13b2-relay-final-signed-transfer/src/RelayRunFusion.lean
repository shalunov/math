import RelayRunClocks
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

theorem RouteIn.chain [Countable V.obj] (r : RouteIn V P L A J f π g)
    (w : Reindex V P L k χ H A U f D forms) (it : Iteration V P L T D₀)
    (sub : V.sub J V.omegaTwo) :
    ∃ u v, Chain V P L u v ∧
      ∀ n i b N F, V.mem n V.omega → cell V g n i b N F → V.app u n = V.app f i ∧ V.app v n = b := by
  obtain ⟨u,v,t,h,z⟩ := r.clocks w sub
  have full : ∀ n m, V.mem n V.omega → V.mem m V.omega → V.sub n m →
      V.sub (V.app u n) (V.app u m) ∧ V.atPair L (V.app v m) (V.app v n) ∧
      Bank13B2.Prefix V (V.app v m) (V.app u n) (V.app v n) := by
    intro n m n₀ m₀ l
    obtain ⟨_,_,_,_,n'⟩ := r.total _ n₀
    obtain ⟨_,_,_,_,m'⟩ := r.total _ m₀
    obtain ⟨a,b⟩ := z _ _ _ _ _ n₀ n'
    obtain ⟨c,d⟩ := z _ _ _ _ _ m₀ m'
    rw [a,b,c,d]
    exact r.line w it sub n₀ m₀ l n' m'
  refine ⟨u,v,⟨t,h,fun _ _ a b c => (full _ _ a b c).1,
    fun _ _ a b c => (full _ _ a b c).2.1,?_,?_⟩,z⟩
  · intro n m a b c x y d
    rw [restrict_pair (full _ _ a b c).2.2]
    exact ⟨And.left,fun i => ⟨i,d⟩⟩
  intro n x n₀ l
  obtain ⟨_,_,_,_,a⟩ := r.total _ n₀
  obtain ⟨b,c⟩ := z _ _ _ _ _ n₀ a
  refine ⟨n,n₀,?_⟩
  rw [b]
  rw [c] at l
  exact (r.sound _ _ _ _ _ n₀ a).earlyAt w.pick.1.c.maps.1 _ l

def fusedAt (V : ZFCModel.{0}) (L f g q : V.obj) :=
  ∀ n i b N F, V.mem n V.omega → cell V g n i b N F →
    V.atPair L q b ∧ Bank13B2.Prefix V q (V.app f i) b

theorem RouteIn.fuse [Countable V.obj] (r : RouteIn V P L A J f π g)
    (w : Reindex V P L k χ H A U f D forms) (it : Iteration V P L T D₀)
    (sub : V.sub J V.omegaTwo)
    (o : V.Ordinal J) (j : V.mem J A) (c : Cut V P (V.app f J) Y) :
    ∃ q, V.mem q Y ∧ fusedAt V L f g q := by
  obtain ⟨u,v,a,d⟩ := r.chain w it sub
  obtain ⟨q,b,t,p,l⟩ := Rise.fusion it a
  refine ⟨q,(c _).mpr ⟨b,?_⟩,?_⟩
  · rintro x ⟨_,h⟩
    obtain ⟨n,n₀,i,_⟩ := (thread_at t).mp h
    obtain ⟨_,_,_,_,k⟩ := r.total _ n₀
    rw [(d _ _ _ _ _ n₀ k).1] at i
    have m := r.sound _ _ _ _ _ n₀ k
    exact CollapseSub w.pick.1.c m.2.1 j (o.1 _ m.1) _ i
  intro n i b' N F n₀ k
  obtain ⟨e,h⟩ := d _ _ _ _ _ n₀ k
  have z := r.sound _ _ _ _ _ n₀ k
  have a₀ := (l _ b).mp (it.orderOn.refl _ b) _ n₀
  have a₁ := p _ n₀ b'
  rw [h] at a₀
  rw [e,h] at a₁
  exact ⟨a₀,a₁.mpr (earlier_prefix it z.condition (z.earlyAt w.pick.1.c.maps.1))⟩

end IU13B2.Dyadic.InternalTree.Loom
