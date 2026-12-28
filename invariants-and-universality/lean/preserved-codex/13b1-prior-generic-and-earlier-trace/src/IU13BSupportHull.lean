import IU13BSupportTail

namespace IU13B1.Supports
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


theorem mapped (h : Hull V H A l₀) (m : V.Map b V.omega B) (n : V.mem b A) :
    ∀ i, V.mem i V.omega → V.mem (V.app b i) A := by
  intro i hi
  have row := h.elements _ n (Fragment.count_map m (sub_bound (fun _ t => t))) _ (m.2 _ hi).2
  have inner := h.elements _ row (Cross.pair_count V _ _) _
    ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact h.elements _ inner (Cross.pair_count V _ _) _
    ((V.laws.pair_spec _ _ _).mpr (.inr rfl))

def Based (V : ZFCModel.{0}) (P A : V.obj) (G : Set V.obj) (p : V.obj) :=
  V.mem p P ∧ ∀ x, V.mem x p → V.mem x A ∧ Occurs V G x

def Local (V : ZFCModel.{0}) (P A : V.obj) (G : Set V.obj) :=
  ∀ p, V.mem p P → V.mem p A → (p ∈ G ↔ Based V P A G p)


variable (sys : System V P L T D φ ψ) (s₀ : Cross.Stage V P L T D Q R a)
    (g : Generic (internalOrder s₀.it.orderOn) G)
    (k₀ : Cut V P d J) (i₀ : V.mem a d) (d' : V.mem d V.omegaTwo)
    {Y₀ : (s₀.world g).obj} (v' : Carrier (checkInclusion s₀.site (s₀.before g))
      J a (segment V G Q) Y₀)
    {Z' : Set (s₀.world g).obj}
    (h' : Generic (internalOrder (tail_order (checkInclusion s₀.site (s₀.before g))
      (cut_order s₀.it.orderOn k₀) v')) Z')

include sys h' i₀ d' in
theorem local_entries [Countable V.obj] {H' A' : (s₀.world g).obj}
    (h : Hull (s₀.world g) H' A' l₀) : Local (s₀.world g) Y₀ A' Z' := by
  intro p m n
  have c := (Hulls.entries s₀.it k₀ v' h p m n).small
  exact ⟨fun hp => ⟨m,fun x t => ⟨h.elements _ n c x t,_,hp,t⟩⟩,
    fun u => (tail_entries sys s₀ g k₀ i₀ d' v' h' m).mpr (fun x t => (u.2 x t).2)⟩

end IU13B1.Supports
