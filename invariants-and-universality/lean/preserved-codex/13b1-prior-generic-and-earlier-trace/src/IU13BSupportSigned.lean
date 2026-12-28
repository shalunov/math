import IU13BSupportFixed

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


/-- The visible readout uses the given trace name t, test name K and
graph f. No substitution of the newly chosen enumeration for b. -/
def Aligned (M : Presentation Ω) (h t K f U y τ q b π v x z : V.obj) (yes : Bool) :=
  ∃ A B j W d Y E r, Refines Ω r q ∧ V.isTrans Y ∧ Count V Y ∧
    Motion.Matrix V B d π v j ∧
    ∀ {G}, ∀ g : Generic Ω G, r ∈ G →
      let N := extension M g
      let e := checkInclusion M g
      ∃ I, Induced V Y B E I ∧ A ∈ I ∧ Visible e (g.name W) I ∧
        Stream V d I = Stream V b G ∧
        Reading.Transport e (Stream V d I) (SetOf N (g.name t)) ∧
        interpret N (g.name W) (e.j j) = g.name y ∧
        g.name (translated M W j) = g.name τ ∧
        Ask M g yes t K f U (translated M W j) x z ∧
        sign yes (SyntaxTree.Evaluates N N.omega (N.power N.omega) (e.j h) (e.j V.empty)
          (e.j (V.succ V.one)) (e.j V.empty) (interpret N (g.name W) (e.j j)) (e.j x))

theorem align (M : Presentation Ω) {h : V.obj} {yes : Bool}
    (rd : Resolved M A b π τ s r v X Y p q t K y)
    (ev : Evaluator M h V.empty (V.succ V.one) V.empty U)
    (l : Refines Ω a q) (hx : real V x)
    (ask : ∀ {G}, ∀ g : Generic Ω G, a ∈ G → Ask M g yes t K f U y x z)
    (k : Fixed M b π v y a) : Aligned M h t K f U y τ q b π v x z yes := by
  obtain ⟨H,A',U',f',W,j,q',le,tr,c,_,_,_,mat,read⟩ := k
  obtain ⟨_,_,_,scan⟩ := rd.2.2
  refine ⟨V.app f' a,_,j,W,_,U',V.app f' M.edges,q',le.trans l,tr,c,mat,?_⟩
  intro G g hq N e
  obtain ⟨i,u,w,eq,jy,ij⟩ := read g hq
  obtain ⟨kt,gr,sg⟩ := ask g (g.weaker _ hq _ le)
  have v₀ := (scan g).2.2.1
  have yt := ((rd.2.1.2 G g).2 kt).2
  refine ⟨_,i,u,w,eq,eq.symm ▸ (scan g).1,ij,jy.trans yt,?_,?_⟩
  · unfold Ask
    rw [jy]
    exact ⟨kt,gr,sg⟩
  rw [ij]
  have yx := ev g _ _ v₀ (real_image e hx)
  exact (congrArg (sign yes) (propext yx)) ▸ sg

end IU13B1.Supports
