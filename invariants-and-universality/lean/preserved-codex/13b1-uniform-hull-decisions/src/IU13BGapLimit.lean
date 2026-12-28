import IU13BGapMatchedCuts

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

include src top next lim pro wf in
theorem countable_limit (z : Generic (internalOrder ordr) Z) (cz : c ∈ Z)
    (g : Generic (internalOrder other) G)
    (mo : V.Ordinal m) (ml : NoLast V m) :
    Fit (Cross.graph ordr) (Cross.graph other) g A W β m Z ↔
    ∀ i, V.mem i W → V.mem i m → Fit (Cross.graph ordr) (Cross.graph other) g A W β i Z := by
  obtain ⟨η,eq⟩ := wf z cz
  have closed (q i y) (mq : V.mem q (Cross.graph ordr).carrier)
      (aq : V.mem q A) (iw : V.mem i W) (pr : Bank13B2.Prefix V q i y) :
      V.mem y (Cross.graph ordr).carrier ∧ V.mem y A := by
    obtain ⟨ia,id,_⟩ := (src.spine.coords _).mp iw
    have n := V.laws.omegaTwo_spec.1.1.1 _ top _ id
    exact ⟨((Cross.graph ordr).valid _).mpr
      (pro.restrict _ n _ _ (((Cross.graph ordr).valid _).mp mq) pr).1,
      src.main.closed _ _ _ aq ia pr⟩
  have cover (x) (w : V.mem x W) (h : V.mem x m) :
      ∃ y, (V.mem y W ∧ V.mem y m) ∧ V.mem x y :=
    ⟨_,⟨active_next src.spine top lim next src.position w,ml _ h⟩,(V.mem_succ _ _).mpr (.inr rfl)⟩
  rw [Gap.across z g eq closed (m := m) (β := β)
    (fun y => V.mem y W ∧ V.mem y m) (fun _ r => r.1) cover (fun _ r => mo.1 _ r.2)]
  exact ⟨fun h _ a b => h _ ⟨a,b⟩,fun h _ r => h _ r.1 r.2⟩

include src top next lim pro wf od in
theorem trace_iff (z : Generic (internalOrder ordr) Z) (cz : c ∈ Z)
    (g : Generic (internalOrder other) G) (shape : ∀ q, V.mem q P → early V q d) :
    Rows (Cross.graph other) g (Cross.graph ordr).carrier A W β = Reading.Trace V A Z ↔
      ∀ i, V.mem i W → Fit (Cross.graph ordr) (Cross.graph other) g A W β i Z := by
  have r := countable_limit ordr other src top next lim pro wf (β := β) z cz g od lim
  have k : Fit (Cross.graph ordr) (Cross.graph other) g A W β d Z ↔
      ∀ i, V.mem i W → Fit (Cross.graph ordr) (Cross.graph other) g A W β i Z :=
    r.trans ⟨fun h _ iw => h _ iw ((src.spine.coords _).mp iw).2.1,fun h _ iw _ => h _ iw⟩
  apply Iff.trans _ k
  constructor
  · intro eq q _ ma _
    rw [eq]
    exact ⟨fun h => h.2,fun h => ⟨ma,h⟩⟩
  intro full
  ext q
  constructor
  · intro u
    exact ⟨u.1,(full _ u.2.1 u.1 (shape _ (((Cross.graph ordr).valid _).mp u.2.1))).mp u⟩
  rintro ⟨m,h⟩
  exact (full _ (((Cross.graph ordr).valid _).mpr (z.valid _ h)) m (shape _ (z.valid _ h))).mpr h

end IU13B1.Gap
