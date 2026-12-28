import RelayDenseHere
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

theorem PrefixView.sheet_dense_here [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (o : Mounted s₁ N₀ Y₀ U₀ S₀) (j : Classical.choose ciDenseHere ∈ l)
    (d : DenseOn V R L X) (n : V.mem N A) (t : Rise.Sheet V a R R X N) :
    denseHere E (readDomain e D G₀) E.omega E.empty (localValue e G₀ f N) := by
  obtain ⟨r,m,w,z,b⟩ := v.parameters
  have k := in_push _ m n
  have y := v.realized.2.2.2.2.2
  rw [←w,←z]
  apply (Classical.choose_spec ciDenseHere E _ v.realized.1 (localValue e G₀ f ∘ push N r)
    (fun i => (y _).mpr ⟨_,k i,rfl⟩)).mp
  apply v.transfer j k
  intro B i I g
  let h := s₁.before g
  let M := s₁.site
  have al := ambient_algebra M h v.large v.carrier i
  have z₀ := (ambient_semantics M h i).domain
  have val (x) (q : V.mem x A) := (z₀ _).mpr (show ∃ a, V.mem a H ∧ h.name a = h.name x from
    ⟨_,v.w.c.hull.inside _ q,rfl⟩)
  apply (Classical.choose_spec ciDenseHere _ _ al.trans (h.name ∘ push N r)
    (fun a => val _ (k a))).mpr
  change denseHere (s₁.world g) (h.name B) (h.name (r 0)) (h.name (r 1)) (h.name N)
  obtain ⟨w',z'⟩ := b I g
  have ω := val _ (m 0)
  rw [w'] at ω
  rw [w',z']
  obtain ⟨W⟩ := stock_exists (s₁.world g)
  obtain ⟨_,_,_,table,_⟩ := o.evaluated g W
  exact full_dense W al (ambient_subsets M h v.large v.carrier i) ω (val _ n)
    (Rise.sheet_dense s₁ g W table d t)

theorem PrefixView.successor_hits [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (o : Mounted s₁ N₀ Y₀ U₀ S₀) (j : Classical.choose ciDenseHere ∈ l)
    (m : ∀ φ ∈ sheetRequests, φ ∈ forms)
    (i : V.mem P A) (y : V.mem R A)
    {X₁ p q t r : E.obj} {W : Stock E}
    (h : Basis E (readDomain e D G₀)) (z : FirstTrace.Roster E (readDomain e D G₀) X₁ p)
    (w : Portion E (readDomain e D G₀) W.Q q) (u : TripleDomain E (readDomain e D G₀) p q t r)
    {F : Set E.obj} (g : LocalFilter E t r (readDomain e D G₀) F)
    (x : V.mem X A) (d : DenseOn V R L X) :
    ∃ p n b, V.mem p A ∧ V.mem n A ∧ V.mem b A ∧ V.mem p X ∧
      V.atPair p a n ∧ Bank13B2.Prefix V p a b ∧ b ∈ G ∧ localValue e G₀ f n ∈ F := by
  obtain ⟨N,n,s,k⟩ := v.locations m i y x
  have p' := little_dense h z w u (v.sheet_dense_here o j d n s)
  obtain ⟨_,l,_,c⟩ := g.meets _ ((v.realized.2.2.2.2.2 _).mpr ⟨_,n,rfl⟩) p'
  obtain ⟨_,_,_,j₁,j₂,j₃,⟨_,_,a',b',c'⟩,e',rfl⟩ := (k _).mp c
  exact ⟨_,_,_,j₁,j₂,j₃,a',b',c',e',l⟩

end IU13B2.Dyadic.InternalTree.Loom
