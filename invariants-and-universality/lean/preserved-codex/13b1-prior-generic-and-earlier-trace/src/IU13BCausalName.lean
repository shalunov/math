import IU13BCausalCanonical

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

def Named (N : Presentation Ω) (P W f j D K β : V.obj) :=
  ∀ {G}, ∀ g : Generic Ω G,
    let e := checkInclusion N g
    Chart (extension N g) (filterObj N g) (extension N g).omega
      (e.j P) (e.j W) (e.j f) (e.j j) (e.j D) (e.j K) (g.name β)

theorem name_chart (N : Presentation Ω) (d : V.Ordinal D) (m : V.Product D A K)
    (P W f j : V.obj) : ∃ β, Named N P W f j D K β := by
  obtain ⟨F,h⟩ := filter_label N
  obtain ⟨φ,c⟩ := markedF
  let val := fun x => (labels_total V N.carrier x).choose
  let s := push F (push (val V.omega) (push (val P) (push (val W) (push (val f)
    (push (val j) (push (val D) (V.env (val K))))))))
  obtain ⟨β,r⟩ := TraceName.restrict N (val K) φ s
  refine ⟨β,?_⟩
  intro G g e
  let E := extension N g
  have old (x) : g.name (val x) = e.j x :=
    (check_eq N g (labels_total V N.carrier x).choose_spec).symm
  apply canonical (ordinal_up e d) (product_up e m)
  intro z
  refine (r g z).trans ((and_congr Iff.rfl (c E _)).trans ?_)
  change (E.mem z (g.name (val K)) ∧ Marked E (g.name F) (g.name (val V.omega))
    (g.name (val P)) (g.name (val W)) (g.name (val f)) (g.name (val j))
    (g.name (val D)) (g.name (val K)) z) ↔ _
  rw [h g,old,old,old,old,old,old,old,e.natural]

end IU13B1.Causal
