import IU13BSupportCut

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


/-- Fixed, preassigned tape and name. The membership matrix is built
once and used under every generic through the strengthened condition. -/
def Fixed (M : Presentation Ω) (b π v y r : V.obj) :=
  ∃ H A U f W j q, Refines Ω q r ∧ V.isTrans U ∧ Count V U ∧
    Fragment.Collapse V H A U f (forms []) ∧ V.mem r A ∧ V.mem b A ∧
    Motion.Matrix V (V.app f M.carrier) (V.app f b) π v j ∧
    ∀ {G}, ∀ g : Generic Ω G, q ∈ G →
      let Z := Collected V A f G
      let e := checkInclusion M g
      Induced V U (V.app f M.carrier) (V.app f M.edges) Z ∧
        V.app f r ∈ Z ∧ Visible e (g.name W) Z ∧
        Stream V (V.app f b) Z = Stream V b G ∧
        g.name (translated M W j) = g.name y ∧
        interpret (extension M g) (g.name W) (e.j j) = g.name y

theorem fixed (sys : System V P L T D φ ψ) (i : V.mem a V.omegaTwo)
    (cut : Cut V P a J) (M : Presentation (internalOrder (cut_order sys.iter.orderOn cut)))
    (a₀ : Count V a) (m : V.Map b V.omega B) (hr : V.mem r J)
    (rd : ∀ {G}, ∀ g : Generic (internalOrder (cut_order sys.iter.orderOn cut)) G,
      real (extension M g) (g.name y) ∧
        ∀ n, V.mem n V.omega → (g.mem (check M g n) (g.name y) ↔ Scan V π v (Stream V b G) n)) :
    Fixed M b π v y r := by
  obtain ⟨z,u,ag⟩ := agenda V P L
  obtain ⟨_,_,H,A,U,f,_,_,_,_,_,_,_,_,h,d,p,_,_,serve⟩ :=
    cut_reader sys i cut M a y a₀ (forms []) [z,u,b,r]
  have ra := p r (by simp)
  have ba := p b (by simp)
  obtain ⟨pow,t,ts,ta⟩ := on_cut sys.iter cut M h.transitive d.collapse d.old
    ag (p _ (by simp)) (p _ (by simp))
  obtain ⟨q,sv⟩ := serve r hr ra
  obtain ⟨_,W,j,_,mat,s⟩ := collapsed M d.collapse d.old m ba π v
  refine ⟨H,A,U,f,W,j,q,sv.2.1,d.collapse.transitive,d.collapse.count,d.collapse,ra,ba,mat,?_⟩
  intro G g q₀ Z e
  have tr := trace_filter (graph_order M) d.tests d.old (to_meets M g) (master_hits M sv.1 g q₀)
  have ind := induced M h.transitive d.collapse d.old d.edges pow ts ta tr
  have rz : V.app f r ∈ Z := ⟨_,g.weaker _ q₀ _ sv.2.1,ra,rfl⟩
  obtain ⟨vis,eq,jr,dig⟩ := s g ind ⟨_,rz⟩
  have k := real_digit M g jr (rd g).1 fun n hn => (dig _ hn).trans ((rd g).2 _ hn).symm
  exact ⟨ind,rz,vis,eq,k,(name_translated M g W j).symm.trans k⟩

end IU13B1.Supports
