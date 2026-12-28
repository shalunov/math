import IU13BSkipSection

namespace IU13B1.Skipped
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

open IU13B1.Prior

open IU13B1.Gap

open IU13B1.PairedCuts
variable {B₁ D₀ g₁ h : V.obj}

open IU13B1.HullDecisions IU13B1.Motion
variable {A₀ : Stock V} {C' a' p' q' : V.obj}

open IU13B.ModelBT.Wadge.Rank
variable {A₂ B₂ C₂ D₂ X₂ Y₂ t₂ U₂ P₂ L₂ T₂ : W'.obj} {e : Inclusion V W'}


theorem signed_cut [Countable V.obj] (sys : System V P L T D φ ψ)
    (s : Cross.Stage V P L T D Q R V.empty)
    (ha : V.mem a V.omegaOne) (nz : V.mem V.empty a) (k : Cut V P a J)
    (N : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G)
    {W : (extension N g).obj} (w : BorelC (extension N g) W)
    (b : ∀ x y, real V x → real V y →
      (∃ p ∈ segment V G R, ∃ v, V.atPair p V.empty v ∧
        ∃ c d, interpret V Q v = V.ordered c d ∧ V.atPair c x y) →
      (V.atPair A x y ↔ (extension N g).mem ((checkInclusion N g).j x) W)) :
    AtOne sys A := by
  obtain ⟨f,f₀⟩ := base_graph N Q R
  obtain ⟨t₀,B₀,c,u⟩ := cantor_events (extension N g)
  refine Sparse.promote sys s.left s.right ha nz k N f₀
    ⟨G,g,t₀,B₀,W,c,u,(borel_equiv c u).mpr w,?_⟩
  intro x y hx hy i
  obtain ⟨p,pg,pr,v,z,l,h,h₁,h₂⟩ := (f₀ g x y hx hy).mp i
  exact (b x y hx hy ⟨p,⟨pg,pr⟩,v,h,z,l,h₁,h₂⟩).symm

theorem intermediate_one (sys : System V P L T D φ ψ)
    (s : Cross.Stage V P L T D Q R a)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) G)
    (j : Inclusion (s.world g) (extension M g))
    (k₀ : ∀ x, j.j ((checkInclusion s.site (s.before g)).j x) = (checkInclusion M g).j x) :
    j.j (s.world g).omegaOne = (extension M g).omegaOne := by
  have one := omega_one sys (.inl s.here) s.left s.site (s.before g)
  exact (congrArg j.j one.symm).trans ((k₀ _).trans (full_omega_one sys M g))

end IU13B1.Skipped
