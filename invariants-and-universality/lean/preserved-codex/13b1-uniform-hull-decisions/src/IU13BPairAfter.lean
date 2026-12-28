import IU13BPairRetain

namespace IU13B1.PairedCuts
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


variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable (ordr : OrderOn V P L) (other : OrderOn V P' L')

variable {α ι : V.obj} {Y₀ Y₂ Z₂ : Set V.obj}

theorem same_segment (ct : Cut V P i Q)
    (r : ∀ x, early V x i → (x ∈ Z ↔ x ∈ G)) :
    segment V Z Q = segment V G Q := by
  ext p
  exact ⟨fun h => ⟨(r _ ((ct _).mp h.2).2).mp h.1,h.2⟩,
    fun h => ⟨(r _ ((ct _).mp h.2).2).mpr h.1,h.2⟩⟩

theorem keep_pair
    (w : JoinedAt ordr other A W f j d K A₁ t f₁ ι α q i Z Y₀)
    (r : ∀ x, early V x i → (x ∈ Z ↔ x ∈ Z₂))
    (s' : ∀ x, early V x (V.app j i) → (x ∈ Y₀ ↔ x ∈ Y₂)) :
    JoinedAt ordr other A W f j d K A₁ t f₁ ι α q i Z₂ Y₂ := by
  obtain ⟨Q,Q',ct,ct',h⟩ := w
  refine ⟨Q,Q',ct,ct',?_⟩
  rw [←same_segment ct r,←same_segment ct' s']
  exact h

def RootPair (ordr : OrderOn V P L) (other : OrderOn V P' L')
    (A W f j d K A₁ t f₁ ι α q a : V.obj) (Z : Set V.obj) :=
  ∃ Y, Generic (internalOrder other) Y ∧ q ∈ Y ∧
    JoinedAt ordr other A W f j d K A₁ t f₁ ι α q (V.succ a) Z Y

def Original (M : Presentation Ω) (x y f : V.obj) (Z : Set V.obj) (z : Generic Ω Z) :=
  (extension M z).atPair (z.name f) (check M z x) (check M z y)

include ordr in
theorem after_first [Countable V.obj] (pro : Projections V P L)
    (ii : V.mem (V.succ a) V.omegaTwo) (hp : V.mem p P)
    (h : Bank13B2.Prefix V p (V.succ a) r)
    (fix : Regraph (Cross.graph ordr) b x y (V.succ a))
    (base : ∀ {Z}, ∀ z : Generic (internalOrder ordr) Z, p ∈ Z →
      Original (Cross.graph ordr) x y b Z z ∧ RootPair ordr other A W f j d K A₁ t f₁ ι α q a Z)
    (z' : Generic (internalOrder ordr) Z) (rz : r ∈ Z) :
    Original (Cross.graph ordr) x y b Z z' ∧ RootPair ordr other A W f j d K A₁ t f₁ ι α q a Z := by
  obtain ⟨G,g,m,ok⟩ := retain ordr pro ii hp h z' rz
  obtain ⟨gr,Y,v,yq,pair⟩ := base g m
  exact ⟨(fix g z' ok).mp gr,Y,v,yq,keep_pair ordr other pair ok (fun _ _ => Iff.rfl)⟩

end IU13B1.PairedCuts
