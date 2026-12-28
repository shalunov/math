import IU13BGapProject

namespace IU13B1.Gap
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

open IU13B1.Prior


theorem tail_projection (e : Inclusion V V') {Y : V'.obj} (c : Carrier e P a G Y)
    (w : RetractAt V P L i) (l : V.sub a i) :
    RetractAt V' Y (e.j L) (e.j i) := by
  intro p q b pr
  obtain ⟨p,⟨m,x,gx,px⟩,rfl⟩ := (c _).mp b
  obtain ⟨u,h⟩ := prefix_exists V p i
  obtain rfl := eq_pre pr (image_prefix e h)
  obtain ⟨um,r,k,t⟩ := w p u m h
  refine ⟨(c _).mpr ⟨u,⟨um,x,gx,(Bank13B2.shorten h l).mpr px⟩,rfl⟩,
    (e.graph _ _ _).mpr r,?_,?_⟩
  · intro z j ez pz
    obtain ⟨z,v,rfl⟩ := (c _).mp j
    exact (e.graph _ _ _).mpr (k _ v.1 ((early_iff e).mp ez) ((e.graph _ _ _).mp pz))
  intro z j ez zu
  obtain ⟨z,⟨z₀,d,gd,zd⟩,rfl⟩ := (c _).mp j
  obtain ⟨y,y₀,yp,yz⟩ := t _ z₀ ((early_iff e).mp ez) ((e.graph _ _ _).mp zu)
  exact ⟨_,(c _).mpr ⟨y,⟨y₀,d,gd,(Bank13B2.shorten yz l).mp zd⟩,rfl⟩,
    (e.graph _ _ _).mpr yp,image_prefix e yz⟩

theorem lifts_raw (o : OrderOn V P L) (M : Presentation (internalOrder o))
    (h : Lifts V M.carrier M.edges A) : Lifts V P L A := by
  intro D a u
  obtain ⟨B,b,v,w⟩ := h D a (fun _ m => (M.valid _).mpr (u _ m))
  refine ⟨B,b,?_,?_⟩
  · intro x
    rw [v]
    constructor
    · rintro ⟨k,y,n,t⟩
      exact ⟨(M.valid _).mp k,y,n,((M.edge _ _).mp t).2.2⟩
    rintro ⟨k,y,n,t⟩
    exact ⟨(M.valid _).mpr k,y,n,(M.edge _ _).mpr ⟨k,u _ n,t⟩⟩
  intro x m n
  obtain ⟨y,r,s,t⟩ := w _ m n
  exact ⟨y,r,s,((M.edge _ _).mp t).2.2⟩

end IU13B1.Gap
