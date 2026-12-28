import IU13BPriorVerdict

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


def Agrees (M : Presentation Ω) (g : Generic Ω G) (A W β i : V.obj) :=
  ∀ p, V.mem p M.carrier → V.mem p A → early V p i →
    (p ∈ Rows M g M.carrier A W β ↔ p ∈ G)

theorem earlier {g : Generic Ω G} (mf : V.Map f A U) (same : Agrees M g A W β i)
    {F I : (extension M g).obj}
    (ini : Initial (extension M g) (filterObj M g) ((checkInclusion M g).j i) F)
    (ind : InducedBelow M g M.carrier A W f β i I) :
    let e := checkInclusion M g
    Thin (extension M g) (e.j A) (e.j f) F I := by
  intro e z
  rw [ind]
  constructor
  · rintro ⟨q,l,m,rfl⟩
    have a := (same _ l.2.1 l.1 m).mp l
    exact ⟨e.j q,(e.mem _ _).mpr l.1,(ini _).mpr
      ⟨(filter_mem M g _).mpr ⟨q,a,rfl⟩,(early_iff e).mpr m⟩,StemCode.lift_app e mf l.1⟩
  rintro ⟨p,m,h,rfl⟩
  obtain ⟨q,l,rfl⟩ := (e.members _ _).mp m
  obtain ⟨y,z⟩ := (ini _).mp h
  obtain ⟨u,k,b'⟩ := (filter_mem M g (e.j q)).mp y
  obtain rfl := e.inj u q b'
  have r := (early_iff e).mp z
  exact ⟨_,(same _ ((M.valid _).mpr (g.valid _ k)) l r).mpr k,r,(StemCode.lift_app e mf l).symm⟩

end IU13B1.Prior
