import RelayPullInclusion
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

def signedResidual (s : Cross.Stage V P L T D₀ Q R a)
    (M : Presentation (internalOrder s.it.orderOn))
    (g : Generic (internalOrder s.it.orderOn) G)
    (j : Inclusion (s.world g) (extension M g))
    {W : Stock (s.world g)} (z : Generic (tripleOrder W) (s.active g W))
    (l : Inclusion (Ext (factor_first z)) (extension M g))
    (B D f : (s.world g).obj) (n m : (Ext (factor_first z)).obj) (t : (extension M g).obj) :=
  let K := s.world g
  let u := checkInclusion s.site (s.before g)
  let F := factor_first z
  ∃ X, ∃ w : Residual V P a (segment V G Q) u X,
    let N := Cross.graph (w.orderOn s.it.orderOn)
    ∃ b : Generic (internalOrder (w.orderOn s.it.orderOn)) (imageFilter u G),
      let J := extension N b
      let v := checkInclusion N b
      ∃ i : Inclusion J (extension M g), Function.Surjective i.j ∧
        (∀ x, i.j (v.j x) = j.j x) ∧
        (∀ x, i.j (b.name x) = interpret (extension M g) (filterObj M g) (j.j x)) ∧
        i.j (filterObj N b) = filterObj M g ∧
        (∀ x, i.j (interpret J (filterObj N b) (v.j (u.j x))) = g.name x) ∧
        ∃ k : Inclusion (Ext F) J, (∀ x, i.j (k.j x) = l.j x) ∧
          (∀ x, k.j (ck F x) = v.j x) ∧
          signBank F B D f n m ∧ ∃ τ, i.j (b.name τ) = t ∧
            bothSigns J (k.j n) (k.j m) (b.name τ) J.omega ∧
            J.mem (b.name τ) (C J) ∧
            ∀ x y, K.mem x (C K) → K.mem y (C K) →
              (Ext F).atPair (Dyadic.F F) (ck F x) (ck F y) →
              (K.atPair B x y ↔ testPoint J (v.j (K.app f x)) (b.name τ))

theorem signed_residual (s : Cross.Stage V P L T D₀ Q R a)
    (M : Presentation (internalOrder s.it.orderOn))
    (g : Generic (internalOrder s.it.orderOn) G)
    (j : Inclusion (s.world g) (extension M g))
    (p : ∀ x, j.j ((checkInclusion s.site (s.before g)).j x) = (checkInclusion M g).j x)
    {W : Stock (s.world g)} (z : Generic (tripleOrder W) (s.active g W))
    (l : Inclusion (Ext (factor_first z)) (extension M g))
    (h : ∀ x, l.j (ck (factor_first z) x) = j.j x)
    {B D f : (s.world g).obj} {n m : (Ext (factor_first z)).obj} {t : (extension M g).obj}
    (r : (s.world g).Map f (C (s.world g)) D) (q : signBank (factor_first z) B D f n m)
    (u : bothSigns (extension M g) (l.j n) (l.j m) t (extension M g).omega) :
    signedResidual s M g j z l B D f n m t := by
  obtain ⟨X,w,b,i,surj,d,e,b₀,t₀⟩ := residual_rebase s.it s.here s.left M g s.site (s.before g) j p
  let N := Cross.graph (w.orderOn s.it.orderOn)
  let v := checkInclusion N b
  obtain ⟨k,k₀,k₁,y,y₀,y₁⟩ := pull_bank i surj v j d l h q u
  obtain ⟨τ,rfl⟩ := as_name b y
  exact ⟨X,w,b,i,surj,d,e,b₀,t₀,k,k₀,k₁,q,τ,y₀,y₁,
    (assignment_law (factor_first z) r q v k k₁ _).mp y₁⟩

end IU13B2.Dyadic.InternalTree.Loom
