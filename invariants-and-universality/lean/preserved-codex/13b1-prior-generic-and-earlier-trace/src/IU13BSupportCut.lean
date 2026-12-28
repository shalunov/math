import IU13BSupportAgenda

namespace IU13B1.Supports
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


theorem on_cut (it : Iteration V P L T D) (cut : Cut V P a J)
    (M : Presentation (internalOrder (cut_order it.orderOn cut)))
    (u : V.isTrans H) (c : Fragment.Collapse V H A U f (forms l₀))
    (old : V.mem M.carrier A) (ag : Agenda V P L z b)
    (h : V.mem z A) (n : V.mem b A) :
    V.mem (V.power M.carrier) A ∧ ∃ t, Resolver V M.carrier M.edges t ∧ V.mem t A := by
  have sub : V.sub M.carrier P := fun x m => ((cut _).mp ((M.valid x).mp m)).1
  have cp := (V.laws.power_spec _ _).mpr sub
  obtain ⟨⟨_,m,e⟩,_,w,k⟩ := ag
  have y := closed_value u c w n old cp
  rw [k _ sub] at y
  obtain ⟨map,l⟩ := e _ sub
  refine ⟨y,_,⟨map,?_⟩,closed_value u c m h old cp⟩
  intro X x q
  refine (l X x q).trans (and_congr_right fun g => or_congr Iff.rfl ?_)
  exact ⟨fun p r i t => p r i ((M.edge _ _).mp t).2.2,
    fun p r i t => p r i ((M.edge _ _).mpr ⟨(M.valid _).mp i,(M.valid _).mp g,t⟩)⟩

theorem real_digit (M : Presentation Ω) (g : Generic Ω G)
    {u v : (extension M g).obj} (hu : real (extension M g) u) (hv : real (extension M g) v)
    (eq : ∀ i, V.mem i V.omega → (g.mem (check M g i) u ↔ g.mem (check M g i) v)) :
    u = v := by
  by_contra no
  obtain ⟨j,hj,d⟩ := differs hu hv no
  obtain ⟨i,hi,rfl⟩ := (Reading.digit (checkInclusion M g) j).mp hj
  exact d (eq i hi)

theorem collapsed (M : Presentation Ω) (c : Fragment.Collapse V H A U f l₀)
    (m : V.mem M.carrier A) (a : V.Map b V.omega B) (n : V.mem b A)
    (π v : V.obj) :
    ∃ R W j, Represents M (V.app f M.carrier) R W ∧
      Motion.Matrix V (V.app f M.carrier) (V.app f b) π v j ∧
      ∀ {G}, ∀ g : Generic Ω G, Induced V U (V.app f M.carrier) (V.app f M.edges)
          (Collected V A f G) → (Collected V A f G).Nonempty →
        Visible (checkInclusion M g) (g.name W) (Collected V A f G) ∧
        Stream V (V.app f b) (Collected V A f G) = Stream V b G ∧
        real (extension M g) (g.name (translated M W j)) ∧
        ∀ i, V.mem i V.omega → (g.mem (check M g i) (g.name (translated M W j)) ↔
          Scan V π v (Stream V b G) i) := by
  obtain ⟨R,W,t,e⟩ := recorder M c m
  obtain ⟨j,α⟩ := Motion.matrix V (V.app f M.carrier) (V.app f b) π v
  obtain ⟨k,u⟩ := roster_image c a n
  refine ⟨R,W,j,t,α,?_⟩
  intro G g l y
  obtain ⟨x,hx⟩ := y
  have vis := t g
  rw [e g] at vis
  refine ⟨vis,u G,?_⟩
  rw [name_translated,←u G]
  exact Motion.read_matrix vis hx l k α

end IU13B1.Supports
