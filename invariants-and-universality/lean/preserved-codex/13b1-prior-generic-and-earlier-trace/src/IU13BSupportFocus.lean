import IU13BSupportSigned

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


theorem align_at (sys : System V P L T D φ ψ) (i : V.mem a V.omegaOne)
    (cut : Cut V P a J) (M : Presentation (internalOrder (cut_order sys.iter.orderOn cut)))
    {h : V.obj} {yes : Bool}
    (test : TestData M P L a Q R A f U τ p q t K y B l₀ [])
    (ev : Evaluator M h V.empty (V.succ V.one) V.empty U)
    (hx : real V x) (hy : real V z) (free : ¬V.mem x B)
    (ok : sign yes (V.atPair A x z)) :
    ∃ b π v, Aligned M h t K f U y τ q b π v x z yes := by
  obtain ⟨_,_,tr,rd,_,_,fr,_,_,_,_,b,π,_,_,v,_,_,_,data,_,_,res⟩ := test
  obtain ⟨l,le,fx⟩ := fr _ _ hx hy free
  obtain ⟨_,_,_,scan⟩ := res.2.2
  have j := V.laws.omegaTwo_spec
  have fixed' := fixed sys (j.1.1.1 _ j.2.1 _ i) cut M (below_one i) data.read.domain le.1
    (y := y) (π := π) (v := v) (fun g => (scan g).2.2)
  refine ⟨b,π,v,align M res ev le hx ?_ fixed'⟩
  intro G g hl
  have kt := (rd.2 G g).1 (g.weaker _ hl _ le)
  obtain ⟨hp,yt⟩ := (rd.2 G g).2 kt
  have atp := fx G g hl
  have key := tr _ g hp _ _ hx hy atp
  refine ⟨kt,atp,?_⟩
  rw [yt]
  exact (congrArg (sign yes) (propext key)).symm ▸ ok

theorem focused [Countable V.obj] (sys : System V P L T D φ ψ)
    (ready : Scrutiny sys A) (l : List Formula) :
    ∃ Q R a J, Cut V P V.empty Q ∧ Cut V P (V.succ V.empty) R ∧
    V.mem a V.omegaOne ∧ V.mem V.empty a ∧ ∃ k : Cut V P a J,
      let N := Cross.graph (cut_order sys.iter.orderOn k)
      ∃ f U τ p q t K y B h, TestData N P L a Q R A f U τ p q t K y B l [] ∧
        Pairing V h ∧ Evaluator N h V.empty (V.succ V.one) V.empty U ∧
        (∀ x z, real V x → real V z → ¬V.mem x B → ∀ yes, sign yes (V.atPair A x z) →
          ∃ b π v, Aligned N h t K f U y τ q b π v x z yes) ∧
        ∀ θ : Formula, ∀ w, real V w →
          (∀ x z, real V x → real V z →
            θ.holds V.mem (data V N.carrier N.edges t K f U y x z w)) →
          ∃ yes x z, Focus N h t K f U y B q yes θ w x z ∧
            ∃ b π v, Aligned N h t K f U y τ q b π v x z (!yes) := by
  obtain ⟨Q,R,a,J,c,r,i,n,k,f,U,τ,p,q,t,K,y,B,h,d,ph,ev,ask⟩ := ready l []
  let N := Cross.graph (cut_order sys.iter.orderOn k)
  have all (x z) (hx : real V x) (hz : real V z) (j : ¬V.mem x B) (yes)
      (ok : sign yes (V.atPair A x z)) := align_at sys i k N d ev hx hz j ok
  refine ⟨Q,R,a,J,c,r,i,n,k,f,U,τ,p,q,t,K,y,B,h,d,ph,ev,all,?_⟩
  intro θ w hw m
  obtain ⟨yes,x,z,g⟩ := ask θ w hw m
  have bad : ¬ sign yes (V.atPair A x z) := by
    intro ok
    obtain ⟨b,π,v,_,_,j,W,_,_,_,r₀,le,_,_,_,read⟩ :=
      all x z g.1 g.2.1 g.2.2.1 yes ok
    obtain ⟨G,g',m'⟩ := generate _ le.1
    obtain ⟨_,_,_,_,_,_,ij,_,a',_⟩ := read g' m'
    have eq := (name_translated N g' W j).trans ij
    unfold Ask at a'
    rw [eq] at a'
    exact g.2.2.2.1 ((can_iff N _ _ _ _ _ _ _ _).mpr ⟨_,g',a'⟩)
  have ok : sign (!yes) (V.atPair A x z) := by
    cases yes
    · exact Classical.byContradiction bad
    exact bad
  exact ⟨yes,x,z,g,all x z g.1 g.2.1 g.2.2.1 _ ok⟩

end IU13B1.Supports
