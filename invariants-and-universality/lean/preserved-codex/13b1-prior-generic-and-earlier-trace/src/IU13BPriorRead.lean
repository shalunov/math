import IU13BPriorRefine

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


def Listed (V : ZFCModel.{0}) (v b t : V.obj) :=
  ∃ j n r, b = V.ordered j n ∧ V.atPair v j r ∧ V.atPair r n t

theorem listedF : Uniform (fun V s =>
    ∃ b t, s 0 = V.ordered b t ∧ Listed V (s 1) b t) := by
  unfold Listed
  packetFO

def Table (M : Presentation Ω) (X Y R v : V.obj) :=
  ∀ {G}, ∀ g : Generic Ω G, ∀ b t, V.mem b X → V.mem t Y →
    let e := checkInclusion M g
    Listed (extension M g) (g.name v) (e.j b) (e.j t) ↔
      Bank13B2.read V G R (V.ordered b t)

theorem table (M : Presentation Ω) (X Y v : V.obj) :
    ∃ R, Table M X Y R v := by
  obtain ⟨U,k⟩ := V.cartesian X Y
  obtain ⟨u,l⟩ := labels_total V M.carrier U
  obtain ⟨φ,c⟩ := listedF
  obtain ⟨n,h⟩ := TraceName.restrict M u φ (V.env v)
  obtain ⟨R,r⟩ := Cross.digits M U n
  refine ⟨R,?_⟩
  intro G g b t bx ty e
  have j := (product_entry k _ _).mpr ⟨bx,ty⟩
  refine Iff.trans ?_ (Cross.digit_mem M r g j)
  let E := extension M g
  have eq := (h g (e.j (V.ordered b t))).trans
    (and_congr_right fun _ => c E (push (e.j (V.ordered b t)) (g.name ∘ V.env v)))
  change E.mem (e.j (V.ordered b t)) (g.name n) ↔ E.mem (e.j (V.ordered b t)) (g.name u) ∧
    ∃ i j, e.j (V.ordered b t) = E.ordered i j ∧ Listed E (g.name v) i j at eq
  have m : E.mem (e.j (V.ordered b t)) (g.name u) := (check_eq M g l) ▸ (e.mem _ _).mpr j
  refine Iff.trans ?_ eq.symm
  rw [and_iff_right m,e.ordered]
  constructor
  · exact fun x => ⟨_,_,rfl,x⟩
  rintro ⟨i,j',p',a⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj p'
  exact a

end IU13B1.Prior
