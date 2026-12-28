import RelayConcreteCoupled
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem fresh_graph [Countable V.obj] (sys : System V P L T D₀ φ ψ) (hc : CH V)
    (s : Cross.Stage V P L T D₀ Q R a) (b : Generic (internalOrder sys.iter.orderOn) G)
    {X : (s.world b).obj}
    (w : Residual V P a (segment V G Q) (checkInclusion s.site (s.before b)) X)
    (v : Generic (internalOrder (w.orderOn sys.iter.orderOn)) (imageFilter (checkInclusion s.site (s.before b)) G))
    {P' L' S K : (s.world b).obj} {φ' ψ' : Formula} (sys' : System (s.world b) P' L' S K φ' ψ')
    {Q' R' : (s.world b).obj} (s' : Cross.Stage (s.world b) P' L' S K Q' R' (s.world b).empty)
    {W : Stock (s.world b)} (z : Generic (tripleOrder W) (s.active b W))
    (law : DyadicTables T D₀ a s.site (s.before b) W)
    (l : Inclusion (Ext (factor_first z)) (extension (Cross.graph (w.orderOn sys.iter.orderOn)) v))
    (co : ∀ x, l.j (ck (factor_first z) x) = (checkInclusion (Cross.graph (w.orderOn sys.iter.orderOn)) v).j x)
    {B D f : (s.world b).obj} {n m : (Ext (factor_first z)).obj}
    (map : (s.world b).Map f (C (s.world b)) D) (bank : signBank (factor_first z) B D f n m)
    {x₀ : (extension (Cross.graph (w.orderOn sys.iter.orderOn)) v).obj}
    (x₁ : bothSigns (extension (Cross.graph (w.orderOn sys.iter.orderOn)) v) (l.j n) (l.j m) x₀
      (extension (Cross.graph (w.orderOn sys.iter.orderOn)) v).omega) :
    let E := s.world b
    let M := Cross.graph (w.orderOn sys.iter.orderOn)
    let M' := Cross.graph sys'.iter.orderOn
    ∃ I, ∃ y : Generic (internalOrder sys'.iter.orderOn) I,
      ∃ j : Inclusion (extension M v) (extension M' y), Function.Surjective j.j ∧
        (∀ x, j.j ((checkInclusion M v).j x) = (checkInclusion M' y).j x) ∧
        GraphTrace E Q' R' B f I (checkInclusion M' y) (j.j x₀) := by
  intro E M M'
  obtain ⟨I,y,⟨r,F,p,u⟩,j,surj,co'⟩ := concrete_coupled sys hc s b w v sys'
  have h := (signs_absolute (constraints_up bank.2.2.1 l) (constraints_up bank.2.2.2 l) j x₀).mpr x₁
  have tr := (assignment_law (factor_first z) map bank (checkInclusion M' y) (nestedInclusion l j)
    (fun x => (congrArg j.j (co x)).trans (co' x)) (j.j x₀)).mp h
  refine ⟨I,y,j,surj,co',tr.1,?_⟩
  intro x y₀ h₀ h₁ r₁
  apply tr.2 x y₀ h₀ h₁
  exact root_from_answers s' y z u p
    (observed_active (E := extension M v) s b W law (checkInclusion M v) (G₀ := filterObj M v) (filter_mem M v)) r₁

end IU13B2.Dyadic.InternalTree.Loom
