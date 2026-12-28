import IU13BPriorTransferName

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


variable {h f' U' : V.obj}

theorem complete_trace (rep : Reproduce M B₀ p m f Q R μ)
    (pair : Pairing V h) (ev : Evaluator M h V.empty (V.succ V.one) V.empty U)
    (rel : Reliable M h p τ) (tr : Short.Trace M A f U τ p)
    (gr : BaseGraph B₀ Q R f') (ev' : Evaluator B₀ h V.empty (V.succ V.one) V.empty U') :
    Reliable B₀ h m (translated B₀ μ τ) ∧
      Short.Trace B₀ A f' U' (translated B₀ μ τ) m := by
  refine ⟨⟨rep.1,?_⟩,?_⟩
  · intro G g mg
    obtain ⟨Z,z,mz,v,_⟩ := rep.2 g mg
    exact (transfer_name z g v pair (zero_real V) (rel.2 z mz)).1
  intro G g mg x y hx hy q
  obtain ⟨Z,z,mz,v,eq⟩ := rep.2 g mg
  have graph := (eq x y hx hy).mpr ((gr g x y hx hy).mp q)
  have old := rel.2 z mz
  obtain ⟨a,s⟩ := transfer_name z g v pair hx old
  exact (ev' g _ _ a.1 (real_image (checkInclusion B₀ g) hx)).trans
    (s.trans ((ev z _ _ old.1 (real_image (checkInclusion M z) hx)).symm.trans
      (tr _ z mz _ _ hx hy graph)))

theorem promote_trace [Countable V.obj] (sys : System V P L T D φ ψ)
    (q : Cut V P V.empty Q) (r : Cut V P (V.succ V.empty) R)
    (hk : V.mem k V.omegaOne) (pos : V.mem V.empty k) (c : Cut V P k J)
    (rep : Reproduce M (Cross.graph (cut_order sys.iter.orderOn c)) p m f Q R μ)
    (pair : Pairing V h) (ev : Evaluator M h V.empty (V.succ V.one) V.empty U)
    (rel : Reliable M h p τ) (tr : Short.Trace M A f U τ p) : AtOne sys A := by
  let N := Cross.graph (cut_order sys.iter.orderOn c)
  obtain ⟨f',gr⟩ := base_graph N Q R
  obtain ⟨U',ev'⟩ := evaluator N h V.empty (V.succ V.one) V.empty
  obtain ⟨rel',tr'⟩ := complete_trace rep pair ev rel tr gr ev'
  by_contra no
  obtain ⟨x,y,hx,hy,d,le,bad⟩ :=
    blocks sys no h pair Q R q r k J hk pos c _ _ _ _ gr ev' rel'
  obtain ⟨_,g,dg⟩ := generate _ le.1
  exact (bad g dg).2 (tr' _ g (g.weaker _ dg _ le) _ _ hx hy (bad g dg).1)

end IU13B1.Prior
