import IU13BGapSkip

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

variable (ct : Cut V P i Q) (ct' : Cut V P' k Q')
  (oi : V.Ordinal i) (ok : V.Ordinal k) (sub : V.sub i d)
  (bc : BeforeCut V W j i k) (nm : Named (Cross.graph (cut_order other ct'))
    (Cross.graph ordr).carrier W f j d K ξ)

include src trn od ct oi ok sub bc nm in
theorem localize {Z₀ : Set V.obj}
    (g : Generic (internalOrder other) G)
    (g' : Generic (internalOrder (cut_order other ct')) G₀)
    (left : segment V Z Q = Z₀) (right : segment V G Q' = G₀) :
    Fit (Cross.graph ordr) (Cross.graph other) g A W β i Z ↔
    Fit (Cross.graph ordr) (Cross.graph (cut_order other ct')) g' A W ξ i Z₀ := by
  have same (q) (mp : V.mem q (Cross.graph ordr).carrier) (ep : early V q i) :
      (q ∈ Z ↔ q ∈ Z₀) := by
    rw [←left]
    have v := (ct _).mpr ⟨((Cross.graph ordr).valid _).mp mp,ep⟩
    exact ⟨fun a => ⟨a,v⟩,fun a => a.1⟩
  have a (q) (ep : early V q i) :=
    earlier_rows ordr other src trn ct' ok od oi sub bc g g' right nm ep
  exact ⟨fun w q p r e => (a q e).trans ((w q p r e).trans (same _ p e)),
    fun w q p r e => (a q e).symm.trans ((w q p r e).trans (same _ p e).symm)⟩

include src trn top next lim pro wf od ct oi ok sub bc nm in
theorem travel {Z₀ : Set V.obj}
    (z : Generic (internalOrder ordr) Z) (cz : c ∈ Z)
    (g : Generic (internalOrder other) G)
    (g' : Generic (internalOrder (cut_order other ct')) G₀)
    (left : segment V Z Q = Z₀) (right : segment V G Q' = G₀)
    (step : V.sub i m) (gap : ∀ x, V.mem x W → V.mem x m → V.mem x i) :
    Fit (Cross.graph ordr) (Cross.graph other) g A W β m Z ↔
    Fit (Cross.graph ordr) (Cross.graph (cut_order other ct')) g' A W ξ i Z₀ :=
  (skip ordr other src top next lim pro wf z cz g step oi gap).trans
    (localize ordr other src trn od ct ct' oi ok sub bc nm g g' left right)

end IU13B1.Gap
