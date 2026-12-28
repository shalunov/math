import IU13BPriorLater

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


theorem invert {N : ZFCModel.{0}} (e : Inclusion V N) (o : Function.Surjective e.j) :
    ∃ j : Inclusion N V, Function.Surjective j.j ∧
      (∀ x, j.j (e.j x) = x) ∧ (∀ y, e.j (j.j y) = y) := by
  choose f h using o
  have b (x) : f (e.j x) = x := e.inj _ _ (h _)
  refine ⟨⟨f,fun x y u => (h x).symm.trans ((congrArg e.j u).trans (h _)),?_⟩,
    fun x => ⟨_,b x⟩,b,h⟩
  intro x y
  rw [←e.mem,h]
  constructor
  · exact fun m => ⟨_,m,b _⟩
  rintro ⟨z,m,rfl⟩
  rwa [h]

theorem pull_iso (M : Presentation Ω) (N : Presentation Ω') (h : Separates N U ρ)
    (g : Generic Ω G) (z : Generic Ω' Z)
    (eq : Pull V U ρ Z = G) :
    ∃ j : Inclusion (extension N z) (extension M g), Function.Surjective j.j ∧
      (∀ x, j.j ((checkInclusion N z).j x) = (checkInclusion M g).j x) ∧
      Visible (checkInclusion M g) (j.j (filterObj N z)) Z := by
  have sub : Motion.View V U G = G := by
    ext x
    exact and_iff_right_of_imp fun m => (show x ∈ Pull V U ρ Z from eq.symm ▸ m).1
  obtain ⟨_,all⟩ := recover M N h
  have v := all g z (eq.trans sub.symm)
  obtain ⟨j,_,e,k⟩ := embed_extension N z v
  obtain ⟨τ,y⟩ := Sparse.represents N U ρ
  have r := y z
  rw [eq] at r
  have d : j.j (z.name τ) = filterObj M g := by
    apply (extension M g).laws.ext
    intro x
    refine (j.members (z.name τ) x).trans (Iff.trans ?_ (filter_mem M g x).symm)
    constructor
    · rintro ⟨b,m,rfl⟩
      obtain ⟨p,pg,rfl⟩ := (r _).mp m
      exact ⟨_,pg,(e _).symm⟩
    rintro ⟨p,pg,rfl⟩
    exact ⟨_,(r _).mpr ⟨_,pg,rfl⟩,e p⟩
  refine ⟨j,?_,e,k.symm ▸ v⟩
  intro x
  obtain ⟨p,rfl⟩ := as_name g x
  refine ⟨interpret (extension N z) (z.name τ) ((checkInclusion N z).j p),?_⟩
  exact (interpret_lift j (z.name τ) ((checkInclusion N z).j p)).trans ((congrArg₂ (interpret (extension M g)) d (e p)).trans (interpret_name M g p))

end IU13B1.Prior
