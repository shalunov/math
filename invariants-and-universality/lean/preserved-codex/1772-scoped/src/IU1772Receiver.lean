import MixedSimultaneous
import MixedSupportGateBound

/-! §17.7.2. Joint entrypoint. The sole local premise of the display
calculation is IU1635.LockedBlock at each actual site. The density
receiver takes the additional original-station mask membership.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u
namespace MixedBV
open Set Order Cardinal Ordinal EastonGround EastonBV EastonBV.Name
open SparseSpectrum MixedSupport MixedSupport.Gate
open DeltaCount (Stage)
variable {κ : Cardinal.{u}} {A : GroundScale κ 0} {S : Set (Index κ)}
  {d : ∀ i, Factor (A.ν i)}
  {gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a}

theorem Reference.earliest {i : Index κ} (r : Reference A gch d i)
    (X : Name (PosetRO r.g.Full)) :
    ∃ t, ∀ j, t ≤ j ↔ ∃ Y : Name (PosetRO (r.g.Before j)), ∀ x y,
      checkedGraphRead (succ (A.ν i)).ord (succ (A.ν i)).ord
        ((before (A.regular i) r.g j).name Y) x y =
      checkedGraphRead (succ (A.ν i)).ord (succ (A.ν i)).ord X x y :=
  site_name_origin (A.regular i) r.cc r.pre.2.2.1 X

/-- Keep every selected order fixed while simultaneously realizing
any prescribed lower segment in each continued coordinate. -/
def Simultaneous (A : GroundScale κ 0) (S : Set (Index κ))
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (d : ∀ i, Factor (A.ν i)) : Prop :=
  Nonempty (∀ i : (Sᶜ : Set (Index κ)), Reference A gch d i.val) ∧
  ∀ (r : ∀ i : (Sᶜ : Set (Index κ)), Reference A gch d i.val),
    (∀ i, Captures (r i).F) →
    ∀ (I : ∀ i : (Sᶜ : Set (Index κ)), Set (Stage (succ (succ (A.ν i.val)))))
      (hI : ∀ i, IsLowerSet (I i)) (p : ProductOrder d),
      ∃ q ≤ p, (∀ i ∈ S, q i = p i) ∧
        ∀ i : (Sᶜ : Set (Index κ)),
          let π := (r i).project
          Witnesses (r i).F (read (r i).g (hI i) (π.read q)) ∧
            ∀ t ∈ upperBounds (I i), slice t (π.read q).val.2 = slice t (π.read p).val.2

theorem receive
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (hκ : κ.IsSingular) (ν : Index κ → Cardinal.{u})
    (reg : ∀ i, (ν i).IsRegular) (below : ∀ i, ν i < κ)
    (cof : ∀ b < κ, ∃ i, b < ν i)
    (first : ∀ i, (∀ j, i ≤ j) → κ.ord.cof < ν i)
    (space : Spacing ν) (S : Set (Index κ))
    (blocks : ∀ i, IU1635.LockedBlock (succ (ν i)) (succ (succ (ν i))) (ν i)) :
    ∃ A : GroundScale κ 0, A.ν = ν ∧ ∃ d, OnSites A S gch d ∧
      PrintedDisplays A S d ∧ Details A S d ∧ GateConclusions A S gch d ∧
      Simultaneous A S gch d := by
  obtain ⟨A,e,d,s,pr,det,g⟩ := receive_same_sites gch hκ ν reg below cof first space S blocks
  exact ⟨A,e,d,s,pr,det,g,references s,simultaneous_sources hκ⟩

#check receive
#print axioms Reference.earliest
#print axioms receive
end MixedBV
end
