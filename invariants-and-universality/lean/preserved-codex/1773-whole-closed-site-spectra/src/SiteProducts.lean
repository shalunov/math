import SiteNamed
import IU1772Relative

/-! The same public product is retained for both the Boolean readout
and the transitive membership interpretation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace ClosedSites
open Set Cardinal Ordinal Order Filter
open scoped Classical
open EastonGround SparseSpectrum MixedBV MixedSupport MixedSupport.Gate
open MixedBV.Ground MixedBV.Ground.Relative IUActualGroundForcing
variable {κ : Cardinal.{u}} {α : Ordinal.{u}} {A : GroundScale κ 0}
    {gch : ∀ t : Cardinal.{u}, ℵ₀ ≤ t → (2 : Cardinal) ^ t = succ t}
    {S : Set (Index κ)}


structure Product (A : GroundScale κ 0)
    (gch : ∀ t : Cardinal.{u}, ℵ₀ ≤ t → (2 : Cardinal) ^ t = succ t)
    (S : Set (Index κ)) where
  d : ∀ i, Factor (A.ν i)
  sites : OnSites A S gch d
  displays : PrintedDisplays A S d
  interpret : ∀ (M : ZFSet.{u}) (h : Contains (ProductOrder d) M) (b : GroundZF M),
    (∀ D L (a : Hyp M D L), Program (stage h) b D L a) ∧
    ∀ (G : Set (stage h).forcing.Conditions) (g : Generic (stage h).forcing G),
      Actual (stage h) g ∧ NamedAt A S (stage h) g ∧ Semantics (stage h) b g ∧
        ∀ i, ¬ PowerSize (extension (stage h).forcing G) (MixedBV.Ground.ord (A.ν i).ord)
          (MixedBV.Ground.ord (succ (succ (A.ν i))).ord)

abbrev Products (A : GroundScale κ 0)
    (gch : ∀ t : Cardinal.{u}, ℵ₀ ≤ t → (2 : Cardinal) ^ t = succ t) :=
  ∀ S : Set (Index κ), Product A gch S

theorem public_products (A : GroundScale κ 0)
    (gch : ∀ t : Cardinal.{u}, ℵ₀ ≤ t → (2 : Cardinal) ^ t = succ t)
    (hκ : κ.IsSingular) : Nonempty (Products A gch) := by
  have build (S : Set (Index κ)) : Nonempty (Product A gch S) := by
    obtain ⟨A',eq,d,onSites,p,_,_,_,_,_,all⟩ :=
      uni_val_mixed_interpretation gch hκ A.ν A.regular A.below A.cofinal
        (fun j _ => A.width j) A.spacing S
    have e : A' = A := by cases A'; cases A; cases eq; rfl
    subst A'
    refine ⟨⟨d,onSites,p,?_⟩⟩
    intro M h b
    refine ⟨(all M h b).1,?_⟩
    intro G g
    obtain ⟨actual,named,_,sem,obs⟩ := (all M h b).2 G g
    exact ⟨actual,named,sem,obs⟩
  exact ⟨fun S => (build S).some⟩

def names (E : Products A gch) (S : Set (Index κ)) :=
  namedSpectrum A.ν (⊤ : PosetRO (ProductOrder (E S).d))

def BooleanConclusion (E : Products A gch) : Prop :=
  (∀ S, NamedValues A S (E S).d ∧
    (∀ c : PosetRO (ProductOrder (E S).d), c ≠ ⊥ → namedSpectrum A.ν c = accumulation S) ∧
    names E S = accumulation S) ∧
  (∀ C : Set (Iic κ.ord.cof.ord), ∀ h : Admissible C, names E (stops h) = C) ∧
  ∀ C : Set (Iic κ.ord.cof.ord), (∃ S, names E S = C) ↔
    IsClosed C ∧ ∀ i ∈ C, ¬ AccPt i (Filter.principal C) → i.val.cof = ℵ₀

theorem boolean_conclusion (hα : κ = ℵ_ α)
    (large : ∀ j, (∀ k, j ≤ k) → α.card < A.ν j) (E : Products A gch) :
    BooleanConclusion E := by
  have nums (S) := named_values hα large (E S).displays
  have hits (S) : names E S = accumulation S :=
    named_exact (nums S) (positive_top (E S).displays)
  refine ⟨fun S => ⟨nums S,fun _ => named_exact (nums S),hits S⟩,
    fun _ h => (hits _).trans (reconstruct h _),?_⟩
  intro C
  simp only [hits]
  exact exactly C

end ClosedSites
end
