import ExactScope

/-! Literal application of the checked public consumer. The ambient point
and the membership assertion are compared only for the identical filter.
This comparison identifies spectra of indices, not cardinal labels. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
universe u
namespace ClosedSites.Shared
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Model
open scoped Classical
variable {M D L V S T E J a b i j k r x y z f g X Y : ZFSet.{u}} {δ : Ordinal.{u}}
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open Ordinal Order
local notation "Ω" => ord ω
variable {α β : Ordinal.{u}} {C : Set (Set.Iic δ)}

open EastonGround SparseSpectrum MixedBV MixedSupport MixedSupport.Gate
open Cardinal
variable {κ : Cardinal.{u}} {J₀ : ZFSet.{u}}

theorem public_bridge
    (gch : ∀ t : Cardinal.{u}, ℵ₀ ≤ t → (2 : Cardinal) ^ t = succ t)
    (hκ : κ.IsSingular) (hα : κ = ℵ_ α) (hn : ℵ_ κ.ord ≠ κ)
    (A : GroundScale κ 0) (wide : ∀ i, (∀ j, i ≤ j) → α.card < A.ν i) :
    Nonempty (Products A gch) ∧ ∀ E₀ : Products A gch,
      let δ := κ.ord.cof.ord
      let D := MixedBV.Ground.ord δ
      ∀ (M L V T E J₀ X Y : ZFSet.{u}), Hyp M D L → Data M D L V T E J₀ X Y →
      (∀ C : Set (Set.Iic δ),
        (∃ S : Input M D, names E₀ (decode S) = C) ↔ GroundClosed M C) ∧
      ∀ (B : GroundZF M)
        (c : ∀ S : Input M D, Contains (ProductOrder (E₀ (decode S)).d) M)
        (G : ∀ S, Set (stage (c S)).forcing.Conditions)
        (g : ∀ S, Generic (stage (c S)).forcing (G S)),
      let P := fun S => (stage (c S)).forcing
      let N := fun S => extension (P S) (G S)
      let pts := fun S => pointSpectrum A ((stage (c S)).generic (g S)).point
      (∀ C : Set (Set.Iic δ), (∃ S, pts S = C) ↔ GroundClosed M C) ∧
      (∀ S, PointValues A (decode S) ((stage (c S)).generic (g S)).point) ∧
      ∀ a b, IndexData M L a b → Wide b L V →
        (∀ S, ¬ Forbidden B (P S) (G S)) →
        (∀ S, Display (N S) D V (selected D L T S.val)) →
        FamilyConclusion B L V a b T E P G ∧
        ∀ S, spectrum (N S) L V δ = pts S ∧ spectrum (N S) L V δ = names E₀ (decode S) := by
  obtain ⟨A',e,_,_,_,prod,all⟩ :=
    (ClosedSites.uni_val_spectrum gch hκ hα hn).2 A.ν A.regular A.below A.cofinal
      (fun i _ => A.width i) A.spacing wide
  have eq : A' = A := by cases A'; cases A; cases e; rfl
  subst A'
  refine ⟨prod,?_⟩
  intro E₀ δ D M L V T E J₀ X Y hyp d
  have n (S : Input M D) := ((all E₀).1.1 (decode S)).2.2
  constructor
  · intro C
    simp only [n]
    exact ground_characterization hyp d C
  intro B c G g P N pts
  have pt (S) := (all E₀).2.1 _ M (c S) B (G S) (g S)
  have eqp (S) : pts S = accumulation (decode S) := (pt S).2.1
  refine ⟨?_,fun S => (pt S).1,?_⟩
  · intro C
    simp only [eqp]
    exact ground_characterization hyp d C
  intro a b ix large safe disp
  have f := apply_shared B hyp d ix large P G g safe disp
  refine ⟨f,fun S => ?_⟩
  have hit : spectrum (N S) L V δ = accumulation (decode S) := (f.1 S).2.2.2.2.2.1.2
  exact ⟨hit.trans (eqp S).symm,hit.trans (n S).symm⟩

end ClosedSites.Shared
end
