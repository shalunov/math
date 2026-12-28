import IU13BGapLimit

namespace IU13B1.Gap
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


variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable (ordr : OrderOn V P L) (other : OrderOn V P' L')
variable (src : Source (Cross.graph ordr) a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (trn : Translation (Cross.graph ordr) (Cross.graph other) d A U f b π v W j K β μ R S D T σ)

variable (od : V.Ordinal d) (top : V.mem d V.omegaTwo) (next : ClosedNext V A)
   (lim : NoLast V d)
   (pro : Projections V P L)
   (ws : ∀ i, V.mem i d → ¬V.mem i a → Window ordr A c i)
   (wt : ∀ k, V.mem k t → Window other A₁ p' k)
   (wf : ∀ {Z}, ∀ z : Generic (internalOrder ordr) Z, c ∈ Z →
      ∃ η, Rows (Cross.graph ordr) z (Cross.graph ordr).carrier A W η = Reading.Trace V A Z)

variable (wp : Projections V P' L') (left : ByEntries ordr) (right : ByEntries other)
   (bound : V.mem (V.sUnion W) d) (mc : V.mem c P) (mp : V.mem p' P')
   (esh : ∀ q, V.mem q P' → early V q t)

def Grids (ordr : OrderOn V P L) (other : OrderOn V P' L')
    (A W f j a d t K β A₁ c p' τ σ : V.obj) :=
  let M := Cross.graph ordr
  let N := Cross.graph other
  V.mem (V.sUnion W) d ∧ V.mem a (V.sUnion W) ∧ ¬ V.mem (V.sUnion W) A ∧
  NoLast V (V.sUnion W) ∧ NoLast V t ∧
  Window ordr A c (V.sUnion W) ∧ ArrayPair ordr other W t c p' j ∧
  (∀ i, V.mem i W → Window ordr A c i ∧ Window other A₁ p' (V.app j i) ∧
    Panel ordr other A W f j d K β A₁ c p' i (V.app j i)) ∧
  ∀ {Z G}, ∀ z : Generic (internalOrder ordr) Z, c ∈ Z →
    ∀ g : Generic (internalOrder other) G,
    (∀ m, V.Ordinal m → NoLast V m →
      (Fit M N g A W β m Z ↔ ∀ i, V.mem i W → V.mem i m → Fit M N g A W β i Z)) ∧
    (Rows N g M.carrier A W β = Reading.Trace V A Z ↔ ∀ i, V.mem i W → Fit M N g A W β i Z) ∧
    ((∀ i, V.mem i W → Fit M N g A W β i Z) →
      ∀ n, V.mem n V.omega → (g.mem (check N g n) (g.name σ) ↔ z.mem (check M z n) (z.name τ)))

include src trn top next lim pro wp left right bound mp esh ws wt wf od in
theorem grids (mc' : Reading.Master V (Cross.graph ordr).carrier (Cross.graph ordr).edges A c)
    (shape : ∀ q, V.mem q P → early V q d) :
    Grids ordr other A W f j a d t K β A₁ c p' τ σ := by
  obtain ⟨a₀,b₀,h⟩ := sup_gap src.spine top src.low lim next src.position bound
  have f₀ := spine_limit src.spine top lim next src.position
  have n : ¬ V.mem (V.sUnion W) a := fun t => not_self (od.2.1 _ bound _ a₀ _ t)
  have cc := ((Cross.graph ordr).valid _).mp mc'.1
  have pair := make_arrays ordr other src top next lim pro wp left right bound cc mp esh
  refine ⟨bound,a₀,b₀,h,f₀,ws _ bound n,pair,?_,?_⟩
  · intro i w
    obtain ⟨_,v,t⟩ := (src.spine.coords _).mp w
    have r := (src.spine.onto.1.2 _ w).1
    exact ⟨ws _ v t,wt _ r,panel ordr other src trn od top next lim pro ws wt wf v t r
      (index_before src.spine w)⟩
  intro Z G z m g
  have eq := trace_iff ordr other src od top next lim pro wf (β := β) z m g shape
  refine ⟨fun _ => countable_limit ordr other src top next lim pro wf z m g,eq,?_⟩
  exact fun h => collapse_read src trn g z (Reading.master_hits _ mc' z m) (eq.mpr h)

end IU13B1.Gap
