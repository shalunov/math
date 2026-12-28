import RelayCanonical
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

theorem Reindex.uniform_record [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q R a) (m : Mounted s N₀ Y₀ U₀ S₀) (a₀ : V.mem a A)
    {d : Cross.Stage V P L T D₀ X Y (V.app f a)} {N' K' J' C' : V.obj}
    (o : Mounted d N' K' J' C') (b₀ : V.mem b X)
    (p₀ : V.mem p A) (p₁ : V.mem p R) (pr : Bank13B2.Prefix V p a x)
    (r : recordsBefore d.site U f Q L τ b x) :
    let M := Cross.graph (cut_order d.it.orderOn d.right)
    ∃ q i N, V.mem q Y ∧ Bank13B2.Prefix V q (V.app f a) b ∧ V.atPair q (V.app f a) i ∧
    nextRecord w.pick.1.c d R a τ N ∧ recordsBefore M U f R L N q p ∧
    ∀ {G}, ∀ g : Generic (internalOrder d.it.orderOn) G, q ∈ G →
      ∀ I, LocalFilter V (V.app f Q) (V.app f L) U I →
        Visible (checkInclusion d.site (d.before g)) ((d.before g).name τ) I →
      ∀ W : Stock (d.world g),
      let J := raisedFilter V A R L a (pullLocal V A f I) (d.world g)
        (localValue (checkInclusion d.site (d.before g)) ((d.before g).name τ) f) (d.active g W)
      followsAt V A U f Q R L p (pullLocal V A f I) J ∧
      segment V (ownFilter V A f J) (V.app f Q) = I ∧
      Visible (checkInclusion M (d.after g)) ((d.after g).name N) (ownFilter V A f J) := by
  intro M
  obtain ⟨N,n⟩ := next_record w.pick.1.c o R a τ
  obtain ⟨q,i,y,t,z,l⟩ := w.uniform_stage sys s m a₀ o b₀ p₀ p₁ pr r
  refine ⟨_,_,_,y,t,z,n,?_,?_⟩
  · intro G g j
    obtain ⟨u,k⟩ := (d.right _).mp y
    obtain ⟨_,h,rfl,e⟩ := lift_given d.it d.next d.right g u (earlier_prefix d.it u k) j
    have hb := h.weaker _ e _ ⟨u,((d.left _).mp b₀).1,
      (d.it.projections.restrict _ d.here _ _ u t).2.1⟩
    obtain ⟨I,h₀,v,_⟩ := r (d.before h) ⟨hb,b₀⟩
    obtain ⟨W⟩ := stock_exists (d.world h)
    have a := (l h e I h₀ v W).1
    exact ⟨_,a.2.2.2.1,n.visible h h₀ v W,a.2.2.2.2.2⟩
  intro G g j I h v W J
  have a := l g j I h v W
  exact ⟨a.1,a.2.1,n.visible g h v W⟩

end IU13B2.Dyadic.InternalTree.Loom
