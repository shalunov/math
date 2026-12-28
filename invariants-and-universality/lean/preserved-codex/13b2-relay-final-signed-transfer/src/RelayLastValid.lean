import RelayRaisedValue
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

def validAll (V : ZFCModel.{0}) (H o z i : V.obj) :=
  ∀ X, V.mem X H → realPart V H o X → validHere V H o z X i

theorem ciLastValid : codesIn (fun V H r => validAll V H (r 1) (r 2) (r 0)) :=
  ciAll (ciImp (ciRealPart 2 0) (ciValidHere 2 3 0 1))

theorem PrefixView.last_valid [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (o : Mounted s₁ N₀ Y₀ U₀ S₀) (j : Classical.choose ciLastValid ∈ l)
    (a₀ : V.mem p R) (i₀ : V.mem i A) (x₀ : V.mem x A)
    (pr : Bank13B2.Prefix V p a x) (t₀ : V.atPair p a i) (g : x ∈ G)
    {X₁ p₁ q₁ t r : E.obj} {W : Stock E}
    (z : FirstTrace.Roster E (readDomain e D G₀) X₁ p₁)
    (w : Portion E (readDomain e D G₀) W.Q q₁)
    (u : TripleDomain E (readDomain e D G₀) p₁ q₁ t r) :
    E.mem (localValue e G₀ f i) t := by
  obtain ⟨s,n,ω,ε,h⟩ := v.parameters
  have y := v.realized.2.2.2.2.2
  have b := in_push _ n i₀
  have h₀ : validAll E (readDomain e D G₀) E.omega E.empty (localValue e G₀ f i) := by
    rw [←ω,←ε]
    apply (Classical.choose_spec ciLastValid E _ v.realized.1 (localValue e G₀ f ∘ push i s)
      (fun a => (y _).mpr ⟨_,b a,rfl⟩)).mp
    obtain ⟨B,d⟩ := V.cartesian H Q
    apply v.w.downward v.large s₁ v.pos v.prod d ((own_iff v.w.c x₀).mpr g) x₀
      v.gen v.visible j b
    intro I r m
    have β : V.Product H s₁.site.carrier B := by
      rw [show s₁.site.carrier = Q from graph_carrier _]; exact d
    let e' := s₁.before r
    have alg := ambient_algebra s₁.site e' v.large v.carrier β
    have sub := ambient_subsets s₁.site e' v.large v.carrier β
    have dom := (ambient_semantics s₁.site e' β).domain
    have point (x) (a : V.mem x A) := (dom _).mpr
      (show ∃ u, V.mem u H ∧ e'.name u = e'.name x from ⟨_,v.w.c.hull.inside _ a,rfl⟩)
    apply (Classical.choose_spec ciLastValid _ _ alg.trans (e'.name ∘ push i s)
      (fun a => point _ (b a))).mpr
    change validAll (s₁.world r) (e'.name B) (e'.name (s 0)) (e'.name (s 1)) (e'.name i)
    obtain ⟨k,l⟩ := h _ r
    have om := point _ (n 0)
    rw [k] at om
    rw [k,l]
    intro X m' z'
    obtain rfl := (real_unique alg sub om m' z').symm
    obtain ⟨W'⟩ := stock_exists (s₁.world r)
    obtain ⟨_,_,_,l',_⟩ := o.evaluated r W'
    have xq := (s₁.left _).mpr ⟨(s₁.it.projections.restrict _ s₁.here _ _
      ((s₁.right _).mp a₀).1 pr).1,prefix_early pr⟩
    have f' : Fiber V a R (segment V I Q) p i := ⟨a₀,t₀,_,⟨m,xq⟩,pr⟩
    exact (full_valid W' alg sub m' (point _ i₀)).mpr (l'.names _ (permit s₁ f'))
  exact (local_valid z w u).mp (h₀ _ z.space (real_part z))

end IU13B2.Dyadic.InternalTree.Loom
