import IU13BGapTimelyHits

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


def Ladder (ordr : OrderOn V P L) (A t q : V.obj) (F : Set V.obj) :=
  ∃ Z, ∀ i, V.mem i t → ∀ Q, ∀ l : Cut V P i Q,
    Generic (internalOrder (cut_order ordr l)) (segment V Z Q) ∧
    (∀ x, Bank13B2.Prefix V q i x → x ∈ segment V Z Q) ∧
    ∀ p, V.mem p A → V.mem p Q → (p ∈ F ↔ p ∈ Z)

theorem approach [Countable V.obj] (ordr : OrderOn V P L)
    (pro : Projections V P L) (sub : V.sub t V.omegaTwo)
    (ot : V.Ordinal t) (hq : V.mem q P) (lad : Ladder ordr A t q G) :
    Approaches ordr A t q G := by
  obtain ⟨Z,steps⟩ := lad
  have lift (i) (m : V.mem i t) : ∃ Y, Generic (internalOrder ordr) Y ∧ q ∈ Y ∧
      ∀ p, V.mem p P → early V p i → (p ∈ Z ↔ p ∈ Y) ∧ (V.mem p A → (p ∈ G ↔ p ∈ Y)) := by
    obtain ⟨Q,c'⟩ := cut_exists V P i
    obtain ⟨z,has,ok⟩ := steps _ m _ c'
    obtain ⟨x,e⟩ := prefix_exists V q i
    obtain ⟨Y,g,w,k⟩ := enlarge ordr pro (sub _ m) c' z hq e (has _ e)
    refine ⟨Y,g,k,?_⟩
    intro p mp ep
    have a := (c' _).mpr ⟨mp,ep⟩
    have eq : p ∈ Z ↔ p ∈ Y := by
      have l : p ∈ segment V Z Q ↔ p ∈ segment V Y Q := by rw [w]
      exact (and_iff_left a).symm.trans (l.trans (and_iff_left a))
    exact ⟨eq,fun pa => (ok _ pa a).trans eq⟩
  intro i m
  obtain ⟨Y,g,k,u⟩ := lift i m
  refine ⟨Y,g,k,?_⟩
  intro x y e j l
  have w : ∃ s, V.mem s t ∧ V.sub i s ∧ V.sub j s := by
    rcases ot.2.2 _ _ m l with rfl|a|a
    · exact ⟨_,m,fun _ h => h,fun _ h => h⟩
    · exact ⟨_,l,(ord_mem ot l).1 _ a,fun _ h => h⟩
    exact ⟨_,m,fun _ h => h,(ord_mem ot m).1 _ a⟩
  obtain ⟨s,ms,a,b⟩ := w
  obtain ⟨H,z,qh,f⟩ := lift _ ms
  have mp := g.valid _ y
  have hy := (f _ mp (early_mono a e)).1.mp ((u _ mp e).1.mpr y)
  exact ⟨H,z,qh,hy,fun _ v m' e' => (f _ m' (early_mono b e')).2 v⟩

end IU13B1.Gap
