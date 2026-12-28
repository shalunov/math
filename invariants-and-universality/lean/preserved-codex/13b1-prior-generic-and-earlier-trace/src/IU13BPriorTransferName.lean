import IU13BPriorFirstRelay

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


theorem MatchCut.visible {Ω₃ : IU11121.Forcing.Order V'.toSets} {base : Inclusion V V'}
    {M : Presentation Ω} {h : Generic Ω G} {M₃ : Presentation Ω₃}
    {G₃ : Set V'.obj} {h₃ : Generic Ω₃ G₃} {μ' : V'.obj}
    (same : MatchCut base M h M₃ h₃ μ') :
    Visible (checkInclusion M₃ h₃) (h₃.name μ') (projected base G) := by
  obtain ⟨k,_,co,f⟩ := same
  intro y
  rw [←f]
  refine (k.members _ _).trans ?_
  constructor
  · rintro ⟨x,m,rfl⟩
    obtain ⟨p,pg,rfl⟩ := (filter_mem M h _).mp m
    exact ⟨_,⟨_,pg,rfl⟩,(co _).symm⟩
  rintro ⟨_,⟨_,pg,rfl⟩,rfl⟩
  exact ⟨_,(filter_mem M h _).mpr ⟨_,pg,rfl⟩,co _⟩

def Reproduce (M : Presentation Ω) (N : Presentation Ω') (p m f Q R μ : V.obj) :=
  Ω'.valid m ∧ ∀ {G}, ∀ g : Generic Ω' G, m ∈ G →
    ∃ Z, ∃ z : Generic Ω Z, p ∈ Z ∧ Visible (checkInclusion N g) (g.name μ) Z ∧
      ∀ x y, real V x → real V y →
        ((extension M z).atPair (z.name f) (check M z x) (check M z y) ↔
          ∃ q ∈ G, Mark V Q R q (V.ordered x y))

open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {h : V.obj}

theorem transfer_name (z : Generic Ω Z) (g : Generic Ω' G)
    (v : Visible (checkInclusion B₀ g) (g.name μ) Z)
    (pair : Pairing V h) (hx : real V x) (adm : Admits M z h τ) :
    let e := checkInclusion B₀ g
    let i := checkInclusion M z
    let E := extension B₀ g
    Admits B₀ g h (translated B₀ μ τ) ∧
    (Accepts E (e.j h) (e.j V.empty) (e.j (V.succ V.one)) (g.name (translated B₀ μ τ)) (e.j x) ↔
      Accepts (extension M z) (i.j h) (i.j V.empty) (i.j (V.succ V.one)) (z.name τ) (i.j x)) := by
  intro e i E
  obtain ⟨j,n,c,_⟩ := embed_extension M z v
  have eq : j.j (z.name τ) = g.name (translated B₀ μ τ) :=
    (n _).trans (name_translated B₀ g μ τ).symm
  have valid : ValidCode (extension M z) (i.j h) (i.j V.empty) (i.j (V.succ V.one)) (z.name τ) :=
    ⟨adm.2.1,adm.2.2⟩
  obtain ⟨a,t⟩ := under_inclusion i j pair hx valid
  have base (x) : j.j (i.j x) = e.j x := c x
  have r := real_image j adm.1
  simp only [compose,base,eq] at a t r
  exact ⟨⟨r,a.1,a.2⟩,t⟩

end IU13B1.Prior
