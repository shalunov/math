import RelayLink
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

def activePoint (V : ZFCModel.{0}) (A R a : V.obj) (G : Set V.obj)
    (E : ZFCModel.{0}) (val : V.obj → E.obj) (F : Set E.obj) (p : V.obj) :=
  V.mem p A ∧ V.mem p R ∧ ∃ x i, V.mem x A ∧ V.mem i A ∧ Bank13B2.Prefix V p a x ∧
    V.atPair p a i ∧ x ∈ G ∧ val i ∈ F

theorem PrefixView.active_compatible [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (o : Mounted s₁ N₀ Y₀ U₀ S₀) (j : Classical.choose ciCompatible ∈ l)
    {X₁ p₀ q₀ t r : E.obj} {W : Stock E}
    (h : Basis E (readDomain e D G₀)) (z : FirstTrace.Roster E (readDomain e D G₀) X₁ p₀)
    (w : Portion E (readDomain e D G₀) W.Q q₀) (u : TripleDomain E (readDomain e D G₀) p₀ q₀ t r)
    {F : Set E.obj} (g : LocalFilter E t r (readDomain e D G₀) F)
    (m : activePoint V A R a G E (localValue e G₀ f) F p)
    (n : activePoint V A R a G E (localValue e G₀ f) F q) :
    Bank13B2.common V R L p q := by
  obtain ⟨_,p₁,x,i,x₀,i₀,p₂,p₃,gₓ,a₀⟩ := m
  obtain ⟨_,q₁,y,b,y₀,b₀,q₂,q₃,gᵧ,a₁⟩ := n
  obtain ⟨c,c₀,c₁,ix,iy,lp,lq⟩ := v.common_prefix x₀ y₀ gₓ gᵧ
  obtain ⟨s,k,ω,ε,o₀⟩ := v.parameters
  let ρ := push i (push b s)
  have k₀ : ∀ n, V.mem (ρ n) A := in_push _ (in_push _ k b₀) i₀
  obtain ⟨B,z₀⟩ := V.cartesian H Q
  obtain ⟨_,_,_,d,⟨I,m₀,n₀⟩,eq⟩ := v.w.full_test v.large s₁ v.pos v.prod z₀
    ((own_iff v.w.c c₀).mpr c₁) c₀ v.gen v.visible j k₀
  have cc := local_compatible h z w u g a₀ a₁
  rw [←ω,←ε] at cc
  have sm := v.realized.2.2.2.2.2
  have read := (eq _ m₀ n₀).mpr
    ((Classical.choose_spec ciCompatible E _ v.realized.1 (localValue e G₀ f ∘ ρ)
      (fun i => (sm _).mpr ⟨_,k₀ i,rfl⟩)).mpr cc)
  let a' := s₁.before m₀
  have β : V.Product H s₁.site.carrier B := by rw [show s₁.site.carrier = Q from graph_carrier _]; exact z₀
  have alg := ambient_algebra s₁.site a' v.large v.carrier β
  have dom := (ambient_semantics s₁.site a' β).domain
  have point (x) (m : V.mem x A) := (dom _).mpr
    (show ∃ u, V.mem u H ∧ a'.name u = a'.name x from ⟨_,v.w.c.hull.inside _ m,rfl⟩)
  have c' := (Classical.choose_spec ciCompatible _ _ alg.trans (a'.name ∘ ρ)
    (fun j => point _ (k₀ j))).mp read
  change compatibleHere (s₁.world m₀) (a'.name B) (a'.name (s 0)) (a'.name (s 1))
    (a'.name i) (a'.name b) at c'
  obtain ⟨t₀,t₁⟩ := o₀ _ m₀
  have aω := point _ (k 0)
  rw [t₀] at aω
  rw [t₀,t₁] at c'
  obtain ⟨W'⟩ := stock_exists (s₁.world m₀)
  obtain ⟨_,_,_,l',_⟩ := o.evaluated m₀ W'
  have r₀ := s₁.before_meets m₀
  have ic := r₀.weak _ _ ⟨n₀,d.1⟩ d.2.1 d.2.2
  have p' : Fiber V a R (segment V I Q) p i := ⟨p₁,p₃,_,r₀.weak _ _ ic ix lp,p₂⟩
  have q' : Fiber V a R (segment V I Q) q b := ⟨q₁,q₃,_,r₀.weak _ _ ic iy lq,q₂⟩
  exact Rise.back s₁ m₀ W' l' p' q' (reflect_compatible W' alg
    (ambient_subsets s₁.site a' v.large v.carrier β) aω (l'.names _ (permit s₁ p'))
      (l'.names _ (permit s₁ q')) c')

end IU13B2.Dyadic.InternalTree.Loom
