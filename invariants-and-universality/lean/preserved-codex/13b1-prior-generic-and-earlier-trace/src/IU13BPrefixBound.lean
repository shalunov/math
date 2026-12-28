import IU13BPrefixRecover

namespace IU13B1.Causal
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}
variable {δ : Rule}
variable {o : V.obj}
variable {β : V.obj}
variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (tr : Translation M B₀ d A U f b π v W j K β μ R S D T σ)
variable {Ω₁ : IU11121.Forcing.Order V.toSets} {M₁ : Presentation Ω₁}
variable {h : V.obj}
variable (nxt : Next B₀ A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
variable {U₀ ρ₀ f₀ f' u' g' z' C' B' τ' t' U' : V.obj} {A₀ : Stock V}
variable {Rel : Set V.obj → Set V.obj → Prop}
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable {N : V.obj} {α γ Λ : V.obj} {φ₀ ψ₀ : Formula}


theorem bound_child (h : V.atPair y d r) (j : V.atPair d x p) :
    V.mem x (children V (V.sUnion (children V y))) :=
  (V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr ⟨_,
    (V.laws.union_spec _ _).mpr ⟨_,child_mem h,j⟩,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,
    (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

theorem atom_name (M : Presentation Ω) (y : V.obj) :
    ∃ Λ, ∀ {G}, ∀ g : Generic Ω G, ∀ x, g.mem x (g.name y) →
      ∀ z, g.mem z x → g.mem z (g.name Λ) := by
  obtain ⟨Λ,t⟩ := TraceName.all_names M (children V (V.sUnion (children V y)))
  refine ⟨Λ,?_⟩
  intro G g x hx z hz
  obtain ⟨d,_,_,h,rfl⟩ := (g.members _ _).mp hx
  obtain ⟨a,_,_,u,rfl⟩ := (g.members _ _).mp hz
  exact (t g _).mpr ⟨_,bound_child h u,rfl⟩

theorem cone_code (M : Presentation Ω) (a : Universe V k χ H)
    (hy : V.mem y H) (hK : V.mem K H) (c : Cone Ω p K) (ν : V.obj) :
    ∃ w, V.mem w H ∧ ∀ {G}, ∀ g : Generic Ω G, p ∈ G →
      g.mem (g.name ν) (g.name y) → g.name w = g.name ν := by
  let B := children V (V.sUnion (children V y))
  obtain ⟨w,d⟩ := V.relate B K (push M.edges (V.env ν))
    (fun s => Belongs V (s 2) (s 1) (s 0) (s 3)) (by apply dBelongs)
  change V.Rel B K w (fun x r => Belongs V M.edges r x ν) at d
  obtain ⟨A,l⟩ := V.cartesian B K
  have m := small_union a (small_union a (small_union a (small_union a (small_union a hy))))
  refine ⟨w,a.subset (small_product a m hK l) (fun _ v => (l _).mpr (d.1 _ v)),?_⟩
  intro G g hp t
  apply (extension M g).laws.ext
  intro z
  refine (g.members z w).trans ?_
  constructor
  · rintro ⟨x,r,h,i,rfl⟩
    obtain ⟨_,_,u,k₀,l₀⟩ := d.1 _ i
    obtain ⟨rfl,rfl⟩ := ordered_inj l₀
    exact (satisfaction M g (.mem 0 1) (push x (V.env ν))).mpr ⟨_,h,(d.2 _ _ u k₀).mp i⟩
  intro h
  obtain ⟨y',_,_,j,o⟩ := (g.members _ _).mp t
  obtain ⟨x,q,_,i,rfl⟩ := (g.members _ _).mp (show g.mem z (g.name y') from o.symm ▸ h)
  obtain ⟨r,l₀,t₀⟩ := (g.truth (push x (V.env ν)) (.mem 0 1)).mp h
  obtain ⟨s,b',s₀,s₁⟩ := g.directed _ l₀ _ hp
  have u := (interpret_iff M _ _ s₀.1).mpr (IU11121.Forcing.monotone _ _ _ t₀ s₀)
  exact ⟨_,_,b',(d.2 _ _ (bound_child j i) ((c _).mpr s₁)).mpr u,rfl⟩

end IU13B1.Causal
