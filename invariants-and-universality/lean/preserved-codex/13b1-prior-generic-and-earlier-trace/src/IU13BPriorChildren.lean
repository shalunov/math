import IU13BPriorIndexHit

namespace IU13B1.Prior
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

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


def Keys (V : ZFCModel.{0}) (d T X Y : V.obj) :=
  ∃ J, V.Product d T J ∧ V.Product J V.omega X ∧ V.Product T T Y

theorem keys (V : ZFCModel.{0}) (d T : V.obj) : ∃ X Y, Keys V d T X Y := by
  obtain ⟨J,j'⟩ := V.cartesian d T
  obtain ⟨X,x₀⟩ := V.cartesian J V.omega
  obtain ⟨Y,y₀⟩ := V.cartesian T T
  exact ⟨_,_,J,j',x₀,y₀⟩

theorem DeskSet.children (a : DeskSet M X Y v l b) (g : Generic Ω G)
    (d' : Collapse V H A U f (Causal.missed :: l₀)) (h : V.isTrans H)
    (ml : V.mem l A) (mb : V.mem b A) (hit : Reading.Hits V M.carrier M.edges A G)
    (key : Keys V d T X Y) (ix : V.mem i d) (ia : V.mem i A)
    (dir : Directory (extension M g) (extension M g).omega (filterObj M g)
      ((checkInclusion M g).j d) ((checkInclusion M g).j T) (g.name v))
    {I₁ : (extension M g).obj}
    (ini : Initial (extension M g) (filterObj M g) ((checkInclusion M g).j i) I₁) :
    Children (extension M g) ((checkInclusion M g).j T) ((checkInclusion M g).j A) I₁ := by
  let E₁ := extension M g
  let e := checkInclusion M g
  obtain ⟨J,k',x',y'⟩ := key
  intro w t' m c z z'
  obtain ⟨x,x₀,rfl⟩ := (e.members _ _).mp t'
  have xa := (e.mem _ _).mp m
  obtain ⟨_,r,rfl,g₁,g₂,i',u,H',eq,ih,rs⟩ :=
    dir _ _ ((e.mem _ _).mpr ix) ((e.mem _ _).mpr x₀)
  obtain ⟨rfl,rfl⟩ := ordered_inj eq
  obtain rfl := initial_eq ini ih
  obtain ⟨n,y,q,hn,h₀,h₁,⟨_,rfl,j'⟩,l'⟩ := rs _ rfl c _ z'
  rw [←e.natural] at hn
  obtain ⟨n₀,nn,rfl⟩ := (e.members _ _).mp hn
  obtain ⟨y₀,yy,rfl⟩ := (e.members _ _).mp h₀
  obtain ⟨p₀,pp,rfl⟩ := (e.members _ _).mp h₁
  have ix' := (product_entry x' _ _).mpr ⟨(product_entry k' _ _).mpr ⟨ix,x₀⟩,nn⟩
  have ia' := d'.hull.pairs _ _ (d'.hull.pairs _ _ ia xa) (d'.hull.digits _ nn)
  have ty := (product_entry y' _ _).mpr ⟨yy,pp⟩
  obtain ⟨w,w₀,_,j₀,n₁,r₁,eq₁,e₀,e₁⟩ := a.produce g d' h ml mb hit ix' ia' ty (by
    rw [e.ordered,e.ordered,e.ordered]
    exact ⟨_,_,_,rfl,g₁,j'⟩)
  rw [e.ordered,e.ordered] at eq₁
  obtain ⟨rfl,rfl⟩ := ordered_inj eq₁
  obtain rfl := g₂ _ e₀
  obtain ⟨y₁,q₁,w',a₁,a₂,a₃⟩ := l' _ e₁
  obtain ⟨j,w₁,k,rfl,rfl⟩ := Large.Emb.Eval.old_edge e (T := A) (z := y₁) (w := q₁) (by
    change E₁.mem (E₁.ordered y₁ q₁) (e.j A)
    exact w' ▸ (e.mem _ _).mpr w₀)
  obtain ⟨z₀,z₁⟩ := d'.unpack k
  exact ⟨_,_,(e.mem _ _).mpr z₀,(e.mem _ _).mpr z₁,a₁,a₂,a₃.symm⟩

end IU13B1.Prior
