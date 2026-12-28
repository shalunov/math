import IU13BPriorMatchStep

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

open IU13B1.BranchLift
variable (sys : System V P L T D φ ψ)
    (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (stock : Stock (s₀.world g))
variable {Y₀ A₂ h₂ p₂ : (s₀.world g).obj}
  (k₀ : Cut V P d J) (dd : V.mem d V.omegaTwo) (ai : V.mem a d)
  (car : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
  (mt : Mounted s₀ X Y U H)
variable {P₂ L₂ T₂ D₂ f₂ : (s₀.world g).obj} {φ' ψ' : Formula}


variable {Z₂ : Set (s₀.world g).obj}
  (z₂ : Generic (internalOrder (tail_order _ (cut_order s₀.it.orderOn k₀) car)) Z₂)

variable {Z' : Set (s₀.world g).obj} (z' : Generic (tripleOrder stock) Z')
variable {V₀ ρ₀ : (s₀.world g).obj}
  (cv : Carrier (checkInclusion s₀.site (s₀.before g)) R a (segment V G Q) V₀)
  (lk : Link s₀ g stock V₀ ρ₀)

variable {a' P' L' T' D' Q' R' X₀ Y₃ U₃ H₃ p₃ q₃ : V'.obj}
    {G' G₃ : Set V'.obj}
    (s₃ : Cross.Stage V' P' L' T' D' Q' R' a')
    (g₃ : Generic (internalOrder s₃.it.orderOn) G₃)
    (stock₃ : Stock (s₃.world g₃))
    (mt₃ : Mounted s₃ X₀ Y₃ U₃ H₃)
    (l' : Inclusion (s₀.world g) (s₃.world g₃)) (ont : Function.Surjective l'.j)
    (N : Presentation (tripleOrder stock)) (N' : Presentation (tripleOrder stock₃))
variable {G₁ : Set V.obj}


variable (base : Inclusion V V') {μ' τ' : V'.obj}
    (co : ∀ x, l'.j ((checkInclusion s₀.site (s₀.before g)).j x) =
      (checkInclusion s₃.site (s₃.before g₃)).j (base.j x))
    (fl : l'.j (filterObj s₀.site (s₀.before g)) = (s₃.before g₃).name μ')

variable {φ₃ ψ₃ : Formula} (sys₃ : System V' P' L' T' D' φ₃ ψ₃)
variable {m' : V'.obj} {rule : Set V.obj → Set V'.obj → Prop}

def Relay (sys : System V P L T D φ ψ) (sys₃ : System V' P' L' T' D' φ₃ ψ₃)
    (base : Inclusion V V') (p : V.obj) (rule : Set V.obj → Set V'.obj → Prop)
    (oa : V.mem a V.omegaTwo) (oa' : V'.mem a' V'.omegaTwo)
    (cut : Cut V P a Q) (cut' : Cut V' P' a' Q') (m' μ' : V'.obj) :=
  V'.mem m' Q' ∧
  ∀ {G₃}, ∀ g₃ : Generic (internalOrder sys₃.iter.orderOn) G₃, m' ∈ G₃ →
    ∃ G, ∃ g : Generic (internalOrder sys.iter.orderOn) G,
      p ∈ G ∧ rule G G₃ ∧
        MatchCut base (Cross.graph (cut_order sys.iter.orderOn cut)) (segment_generic sys.iter oa cut g)
          (Cross.graph (cut_order sys₃.iter.orderOn cut')) (segment_generic sys₃.iter oa' cut' g₃) μ'

def StableAt (V V' : ZFCModel.{0}) (Q : V.obj) (rule : Set V.obj → Set V'.obj → Prop) :=
  ∀ G G' G₃, segment V G Q = segment V G' Q → rule G G₃ → rule G' G₃

theorem stable_more (b : StableAt V V' Q rule) (sub : V.sub Q R) : StableAt V V' R rule := by
  intro G G' G₃ eq
  apply b
  ext x
  exact ⟨fun h => ⟨(show x ∈ segment V G' R from eq ▸ ⟨h.1,sub _ h.2⟩).1,h.2⟩,
    fun h => ⟨(show x ∈ segment V G R from eq.symm ▸ ⟨h.1,sub _ h.2⟩).1,h.2⟩⟩

theorem before_translate (u : V.obj) (eq : ∀ x, l'.j ((checkInclusion s₀.site (s₀.before g)).j x) =
      (checkInclusion s₃.site (s₃.before g₃)).j (base.j x))
    (filter : l'.j (filterObj s₀.site (s₀.before g)) = (s₃.before g₃).name μ') :
    l'.j ((s₀.before g).name u) = (s₃.before g₃).name (translated s₃.site μ' (base.j u)) :=
  (congrArg l'.j (interpret_name s₀.site (s₀.before g) u).symm).trans
    ((interpret_lift l' _ _).trans ((congrArg₂ (interpret (s₃.world g₃)) filter (eq u)).trans
      (name_translated s₃.site (s₃.before g₃) μ' (base.j u)).symm))

end IU13B1.Prior
