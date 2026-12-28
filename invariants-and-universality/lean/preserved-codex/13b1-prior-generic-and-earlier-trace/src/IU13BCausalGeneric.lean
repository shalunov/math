import IU13BCausalExecutable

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

theorem filter_label (N : Presentation Ω) :
    ∃ n, ∀ {G}, ∀ g : Generic Ω G, g.name n = filterObj N g := by
  obtain ⟨R,r⟩ := V.relate N.carrier N.carrier (V.env V.empty)
    (fun s => s 0 = s 1) (by int16410)
  obtain ⟨n,c⟩ := marked N N.carrier R
  refine ⟨n,?_⟩
  intro G g
  apply (extension N g).laws.ext
  intro x
  refine (c g x).trans (Iff.trans ?_ (filter_mem N g x).symm)
  constructor
  · rintro ⟨i,h,e,p,z,w⟩
    have a : i = p := (r.2 _ _ h ((N.valid _).mpr (g.valid _ z))).mp w
    exact ⟨_,a.symm ▸ z,e⟩
  rintro ⟨i,z,e⟩
  have h := (N.valid _).mpr (g.valid _ z)
  exact ⟨_,h,e,_,z,(r.2 _ _ h h).mpr rfl⟩

def Marked (V : ZFCModel.{0}) (F o P W f j D K z : V.obj) :=
  ∃ B, Chart V F o P W f j D K B ∧ V.mem z B

theorem markedF : Uniform (fun V s =>
    Marked V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0)) := by
  unfold Marked
  apply exF
  apply con
  · apply chartF
  apply memF

end IU13B1.Causal
