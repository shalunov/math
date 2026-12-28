import IU13BGapBook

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


variable (ordr : OrderOn V P L) (pr : Projections V P L) (gl : ByEntries ordr)
    (sub : V.sub t V.omegaTwo) (lim : NoLast V t) (bound : ∀ p, V.mem p P → early V p t)


def ContainsTests (V : ZFCModel.{0}) (P L t A : V.obj) :=
  ∀ p q, V.mem p A → V.mem p P → V.mem q A → V.mem q P →
    ∃ D, V.mem D A ∧ Distinguishes V P L t p q D

theorem includes_tests (w : Fragment.Collapse V H A U f l₀) (high : V.isTrans H)
    (miss : Causal.missed ∈ l₀) (tb : TestBook V P L t T b) (bh : V.mem b A) :
    ContainsTests V P L t A := by
  intro p q pa hp qa hq
  exact ⟨_,Causal.lookup w high miss tb.2.1 bh (w.hull.pairs _ _ pa qa)
    ((product_entry tb.1 p q).mpr ⟨hp,hq⟩),tb.2.2 _ _ hp hq⟩

include pr gl sub lim bound in
theorem together [Countable V.obj] (tests : ContainsTests V P L t A)
    (inc : ∀ p ∈ G, V.mem p A ∧ V.mem p P)
    (al : Along V P L t G) (hits : Reading.Hits V P L A G)
    (pg : p ∈ G) (qg : q ∈ G) :
    ∃ r ∈ G, V.atPair L r p ∧ V.atPair L r q := by
  obtain ⟨pa,hp⟩ := inc _ pg
  obtain ⟨qa,hq⟩ := inc _ qg
  obtain ⟨D,da,dg⟩ := tests _ _ pa hp qa hq
  obtain ⟨r,rg,_,m⟩ := hits _ da (open_dense ordr pr gl sub lim bound hp hq dg)
  have k {x} (m : x ∈ G) := consistent ordr pr sub (fun _ h => (inc _ h).2) al rg m
  exact ⟨_,rg,((dg _).mp m).2.resolve_right (fun d => d.elim (k pg) (k qg))⟩

end IU13B1.Gap
