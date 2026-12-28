import IU13BPriorDirectory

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


def Enumerates (M : Presentation Ω) (T d p v : V.obj) :=
  ∀ {G}, ∀ g : Generic Ω G, p ∈ G →
    let L := extension M g
    let e := checkInclusion M g
    Directory L L.omega (filterObj M g) (e.j d) (e.j T) (g.name v)

theorem refine_directory [Countable V.obj] (M : Presentation Ω) (tree : V.isTrans T)
    (d : V.obj) (hp : Ω.valid p) :
    ∃ q v, Refines Ω q p ∧ Enumerates M T d q v := by
  obtain ⟨G,g,hp'⟩ := IU11121.Forcing.generate Ω hp
  obtain ⟨F,fh⟩ := filter_label M
  obtain ⟨φ,c⟩ := directoryF
  obtain ⟨R,u⟩ := directory (trans_image (checkInclusion M g) tree)
    (filterObj M g) ((checkInclusion M g).j d)
  obtain ⟨v,rfl⟩ := as_name g R
  let val := fun x => (labels_total V M.carrier x).choose
  let s := push v (push (val V.omega) (push F (push (val d) (V.env (val T)))))
  have eq {Y} (z : Generic Ω Y) :
      φ.holds z.mem (z.name ∘ s) ↔
      Directory (extension M z) (extension M z).omega (filterObj M z)
        ((checkInclusion M z).j d) ((checkInclusion M z).j T) (z.name v) := by
    let e := checkInclusion M z
    have old (x) : z.name (val x) = e.j x :=
      (check_eq M z (labels_total V M.carrier x).choose_spec).symm
    refine (c (extension M z) (z.name ∘ s)).trans ?_
    change Directory (extension M z) (z.name (val V.omega)) (z.name F)
      (z.name (val d)) (z.name (val T)) (z.name v) ↔ _
    rw [fh z,old,old,old,e.natural]
  obtain ⟨i,j,k⟩ := (g.truth s φ).mp ((eq g).mpr u)
  obtain ⟨q,_,l,r⟩ := g.directed _ hp' _ j
  exact ⟨q,v,l,fun z h => (eq z).mp ((z.truth s φ).mpr ⟨i,z.weaker _ h _ r,k⟩)⟩

end IU13B1.Prior
