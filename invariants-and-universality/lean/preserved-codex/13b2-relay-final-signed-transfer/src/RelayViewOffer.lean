import RelaySignalRefine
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

theorem PrefixView.offer [Countable V.obj] {l : List Formula}
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (j : ciOffer.choose ∈ l)
    (q₀ : V.mem q R) (b : V.mem x A) (d : x ∈ G) (c : Bank13B2.Prefix V q a x)
    (i₀ : V.mem i A) (τ₀ : V.mem τ A)
    (u : V.mem B A) (s : V.mem S A) (u' : V.app f B = B) (s' : V.app f S = S)
    (t : V.isTrans B)
    {X' p' : E.obj}
    (h : Basis E (readDomain e D G₀)) (r : FirstTrace.Roster E (readDomain e D G₀) X' p')
    (z : ∀ I, ∀ g : Generic (internalOrder s₁.it.orderOn) I, q ∈ I →
      let m := checkInclusion s₁.site (s₁.before g)
      namesOffered (s₁.world g) (m.j B) (m.j S) ((s₁.before g).name τ) ((s₁.before g).name i)) :
    namesOffered E (e.j B) (e.j S) (localValue e G₀ f τ) (localValue e G₀ f i) := by
  obtain ⟨o,o₀,o₁,o₂⟩ := v.old_value v.w.c.hull.nat
  obtain ⟨n,n₀,n₁,n₂⟩ := v.old_value u
  obtain ⟨m,m₀,m₁,m₂⟩ := v.old_value s
  unfold collapsed at n₂ m₂ o₂
  rw [u'] at n₂
  rw [s'] at m₂
  rw [v.w.c.omega,e.natural] at o₂
  let a₀ := push o (push n (push m (push τ (V.env i))))
  have y : ∀ j, V.mem (a₀ j) A :=
    in_push _ (in_push _ (in_push _ (in_push _ (fun _ => i₀) τ₀) m₀) n₀) o₀
  obtain ⟨Z,z₀⟩ := V.cartesian H Q
  obtain ⟨w,_,_,g,⟨_,g',k'⟩,eq⟩ := v.w.full_test v.large s₁ v.pos v.prod z₀
    ((own_iff v.w.c b).mpr d) b v.gen v.visible j y
  have w₀ : V.mem w Q := g.1
  have x₀ := (s₁.before g').weaker _ ⟨k',w₀⟩ _ g
  obtain ⟨I,r',eq',q'⟩ := lift_given s₁.it s₁.here s₁.left (s₁.before g')
    ((s₁.right _).mp q₀).1 c x₀
  have w' : w ∈ I := (show w ∈ segment V I Q from eq'.symm ▸
    (show w ∈ segment V _ Q from ⟨k',w₀⟩)).1
  have localMem (i) := (v.realized.2.2.2.2.2 _).mpr
    (show ∃ x, V.mem x A ∧ localValue e G₀ f x = localValue e G₀ f (a₀ i) from ⟨_,y i,rfl⟩)
  apply inner_offer h r (trans_image e t) (localMem 4)
  rw [←n₂,←m₂]
  have loc := (Classical.choose_spec ciOffer E _ v.realized.1 (localValue e G₀ f ∘ a₀) localMem).mp
  rw [←o₂]
  apply loc
  apply (eq _ r' w').mp
  let g₀ := s₁.before r'
  let e₀ := checkInclusion s₁.site g₀
  have b₀ : V.Product H s₁.site.carrier Z := by rwa [show s₁.site.carrier = Q from graph_carrier _]
  have alg := ambient_algebra s₁.site g₀ v.large v.carrier b₀
  have dom := (ambient_semantics s₁.site g₀ b₀).domain
  have point (i) := (dom _).mpr
    (show ∃ t, V.mem t H ∧ g₀.name t = g₀.name (a₀ i) from ⟨_,v.w.c.hull.inside _ (y i),rfl⟩)
  apply (Classical.choose_spec ciOffer _ _ alg.trans (g₀.name ∘ a₀) point).mpr
  have ho : g₀.name o = (s₁.world r').omega := (check_eq _ g₀ o₁).symm.trans e₀.natural
  have hn : g₀.name n = e₀.j B := (check_eq _ g₀ n₁).symm
  have hm : g₀.name m = e₀.j S := (check_eq _ g₀ m₁).symm
  change innerOffer (s₁.world r') (g₀.name Z) (g₀.name o) (g₀.name n) (g₀.name m) (g₀.name τ) (g₀.name i)
  rw [ho,hn,hm]
  exact ambient_offer alg (ambient_subsets _ _ v.large v.carrier b₀) (ambient_images _ _ v.large v.carrier b₀)
    (ho ▸ point 0) (hn ▸ point 1) (trans_image e₀ t) (z _ r' q')

end IU13B2.Dyadic.InternalTree.Loom
