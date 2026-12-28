import IU13BPriorDemand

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


def Fulfils (M : Presentation Ω) (g : Generic Ω G) (H F x y n w : V.obj) :=
  ∀ v, Sole (extension M g) (g.name H) (g.name F) (g.name x) (g.name y) (g.name n) v →
    v = g.name w

theorem fulfils_iff (M : Presentation Ω) (g : Generic Ω G) (H F x y n w : V.obj) :
    (Formula.imp discrepancy .bot).holds g.mem (g.name ∘ requestArgs H F x y n w) ↔
      Fulfils M g H F x y n w := by
  have t := discrepancyF.choose_spec (extension M g) (g.name ∘ requestArgs H F x y n w)
  change discrepancy.holds g.mem _ ↔ ∃ v,
    Sole (extension M g) (g.name H) (g.name F) (g.name x) (g.name y) (g.name n) v ∧ v ≠ g.name w at t
  refine (not_congr t).trans ⟨?_,?_⟩
  · exact fun h _ v => Classical.byContradiction (fun ne => h ⟨_,v,ne⟩)
  exact fun h ⟨_,v,a⟩ => a (h _ v)

theorem fulfil (M : Presentation Ω) (H F x y n : V.obj) :
    ∃ w, ∀ {G}, ∀ g : Generic Ω G, Fulfils M g H F x y n w := by
  obtain ⟨Λ,u⟩ := atom_name M H
  obtain ⟨φ₀,v⟩ := requestF
  obtain ⟨w,d⟩ := TraceName.restrict M Λ φ₀ (requestArgs H F x y n n)
  refine ⟨w,?_⟩
  intro G g a h
  let E := extension M g
  apply E.laws.ext
  intro z
  refine Iff.trans ?_ (d g _).symm
  refine Iff.trans ?_ (and_congr Iff.rfl (v E _)).symm
  change g.mem z a ↔ g.mem z (g.name Λ) ∧ ∃ b,
    Sole E (g.name H) (g.name F) (g.name x) (g.name y) (g.name n) b ∧ g.mem z b
  refine ⟨fun m => ⟨u g _ h.1 _ m,_,h,m⟩,?_⟩
  rintro ⟨_,b,k,m⟩
  exact (h.2.2 b k.2.1) ▸ m

end IU13B1.Prior
