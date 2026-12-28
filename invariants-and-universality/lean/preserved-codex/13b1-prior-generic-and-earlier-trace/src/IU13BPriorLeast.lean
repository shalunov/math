import IU13BPriorMiss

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


theorem least_miss (M : Presentation Ω) (g : Generic Ω G)
    (o : V.Ordinal d) (hi : V.mem i d) (hp : V.atPair p i u)
    (pr : Bank13B2.Prefix V p (V.succ i) x) (ng : x ∉ G) :
    ∃ j v y, V.mem j d ∧ V.atPair p j v ∧ Bank13B2.Prefix V p (V.succ j) y ∧ y ∉ G ∧
      ∀ k w z, V.mem k j → V.atPair p k w → Bank13B2.Prefix V p (V.succ k) z → z ∈ G := by
  let E := extension M g
  let e := checkInclusion M g
  obtain ⟨W',b'⟩ := E.cut (e.j d) (push (filterObj M g) (E.env (e.j p)))
    (fun s => Miss E (s 1) (s 2) (s 0)) (by unfold Miss Bank13B2.Prefix; simp only [E.mem_succ]; int16410)
  change ∀ k, E.mem k W' ↔ E.mem k (e.j d) ∧ Miss E (filterObj M g) (e.j p) k at b'
  have a := (b' _).mpr ⟨(e.mem _ _).mpr hi,(miss_iff (M := M) g pr).mpr ⟨⟨_,hp⟩,ng⟩⟩
  obtain ⟨t,m,h⟩ := E.laws.foundation _ (nonempty_set a)
  obtain ⟨l,k⟩ := (b' _).mp m
  obtain ⟨j,n,rfl⟩ := (e.members _ _).mp l
  obtain ⟨y,ry⟩ := prefix_exists V p (V.succ j)
  obtain ⟨⟨v,hv⟩,yg⟩ := (miss_iff (M := M) g ry).mp k
  refine ⟨j,v,y,n,hv,ry,yg,?_⟩
  intro z w q zj ew rq
  by_contra no
  exact h _ ((e.mem _ _).mpr zj) ((b' _).mpr ⟨(e.mem _ _).mpr (o.1 _ n _ zj),
    (miss_iff (M := M) g rq).mpr ⟨⟨_,ew⟩,no⟩⟩)

end IU13B1.Prior
