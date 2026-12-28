import IU13BWideReader

namespace IU13B1.Wide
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
open IU13B1.Supports IU13B1.Motion IU13B2.Dyadic.InternalTree.Reading
variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g)) (z₀ : Generic (tripleOrder A₀) (s₀.active g A₀))
variable {Y₀ S₀ T₀ B₀ t₀ F₀ w₀ c₀ b₀ ρ σ C' E'₀ J₀ p' q' V₀ n₀ : (s₀.world g).obj}
  (k : Cut V P d J) (d₀ : V.mem d V.omegaTwo) (i : V.mem a d)
  (v : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
variable {r₀ D₀ f₀ U₀ y₀ E₀ x₀ z₁ a₁ f₁ : (s₀.world g).obj}
  {Z₀ Z₁ : Set (s₀.world g).obj} {yes : Bool} {θ : Formula}
variable {H₀ h₀ l₀ l₁ b₁ U₁ τ₁ K₁ t₁ : (s₀.world g).obj}


def Test (K : ZFCModel.{0}) (Y l l' : K.obj) (Z I : Set K.obj) :=
  ∀ n, K.mem n K.omega → (K.app l' n ∈ I ↔
    K.mem (K.app l n) Y ∧ ∀ x, K.mem x (K.app l n) → Supports.Occurs K Z x)

include d₀ i in
theorem support [Countable V.obj] (sys : System V P L T D φ ψ)
    (z : Generic (internalOrder (tail_order (checkInclusion s₀.site (s₀.before g))
      (cut_order s₀.it.orderOn k) v)) Z₀) :
    Test (s₀.world g) Y₀ l₀ l₁ Z₀ Z₁ ↔ SlotsAgree (s₀.world g) l₀ l₁ Z₀ Z₁ := by
  have e (n) : (s₀.world g).app l₀ n ∈ Z₀ ↔
      (s₀.world g).mem ((s₀.world g).app l₀ n) Y₀ ∧
        ∀ x, (s₀.world g).mem x ((s₀.world g).app l₀ n) → Supports.Occurs (s₀.world g) Z₀ x :=
    ⟨fun h => ⟨z.valid _ h,fun _ y => ⟨_,h,y⟩⟩,
      fun h => (tail_entries sys s₀ g k i d₀ v z h.1).mpr h.2⟩
  exact ⟨fun j n u => (e n).trans (j n u).symm,fun j n u => (j n u).symm.trans (e n)⟩

end IU13B1.Wide
