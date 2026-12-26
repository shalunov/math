import MixedLocalOrder
import MixedLocalGraphs
import MixedSeparated

/-! The only local input here is the unmodified §16.3.5 interface.
A site records equality of the entire ordered factor, including its preorder.
Both choices retain every field of the supplied witness.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Order EastonGround EastonBV EastonBV.Name LockedRows SparseSpectrum MixedNames
open DeltaCount (Stage)
variable {ν κ : Cardinal.{u}}
local notation "τ" => succ ν
local notation "η" => succ (succ ν)
local notation "U" => Stage (succ (succ ν))
local notation "V" => Stage (succ ν)
local notation "B₀" => IU1635.Q (succ ν) (succ (succ ν)) ν

/-- No coercion is applied to either order. -/
theorem carrier_order :
    (⟨B₀,inferInstance⟩ : Σ X : Type u, Preorder X) =
    ⟨CoherentRows U ν,inferInstance⟩ := rfl

theorem block_hyp (hν : ν.IsRegular)
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a) :
    IU1635.Hyp τ η ν := by
  have h : ℵ₀ ≤ τ := hν.aleph0_le.trans (le_succ _)
  exact ⟨gch,hν,rfl,lt_succ _,successor_power_of_gch h (gch _ h) le_rfl (succ_ne_zero _)⟩

private theorem dense_all {P : Type u} [Preorder P] (h : ClosedBelow ν P) :
    ClosedBelow ν { _p : P // True } := by
  intro o ho f hf
  obtain ⟨p,hp⟩ := h o ho (fun i => (f i).val) (fun _ _ e => hf e)
  exact ⟨⟨p,trivial⟩,hp⟩

def prepFactor (hyp : IU1635.Hyp τ η ν) (pre : IU1635.Preparation τ η ν) :
    Factor ν where
  carrier := B₀
  inst := inferInstance
  size := pre.1
  D := fun _ => True
  dense p := ⟨⟨p,trivial⟩,le_rfl⟩
  denseClosed := dense_all pre.2.1
  outer := pre.2.2.1
  middle := coherent_preparation_middle_protection_gch hyp.reg (fun a h _ => hyp.gch a h)

def fullFactor (hyp : IU1635.Hyp τ η ν) (pre : IU1635.Preparation τ η ν)
    (g : IU1635.Gates η ν) (sz : g.Size) (cc : g.CC) : Factor ν where
  carrier := g.Full
  inst := inferInstance
  size := g.full_size (hyp.reg.aleph0_le.trans ((le_succ _).trans (le_succ _)))
    hyp.reg pre.1 sz
  D := fun _ => True
  dense p := ⟨⟨p,trivial⟩,le_rfl⟩
  denseClosed := dense_all (g.ground_closed hyp.reg pre.2.1 univ)
  outer := g.mixed_outer_cc hyp.reg pre.2.2.1 cc
  middle := g.mixed_protects hyp.reg (fun a h _ => hyp.gch a h)
    (Classical.choice (mk_ne_zero_iff.1 ((mk_ord_toType τ).trans_ne (succ_ne_zero _)))) cc

/-- The stopping and continuing cases refer to the owner's identical
preparation. Equality includes the factor instance and its dense domain. -/
def Ending (hyp : IU1635.Hyp τ η ν) (stop : Prop) (d : Factor ν) : Prop :=
  ∃ pre : IU1635.Preparation τ η ν, IU1635.Negative τ η ν ∧
    (stop → d = prepFactor hyp pre) ∧
    (¬stop → ∃ (g : IU1635.Gates η ν) (sz : g.Size) (cc : g.CC),
      g.Signed ∧ g.Closed ∧ IU1635.Universal g.Full τ g.host ∧
      IU1635.Powers g.Full τ η ν ∧ IU1635.Guesses g.Full τ ν (IU1635.ladderSet τ ν) ∧
      d = fullFactor hyp pre g sz cc)

theorem ending_exists (hyp : IU1635.Hyp τ η ν) (stop : Prop)
    (h : IU1635.LockedBlock τ η ν) : ∃ d, Ending hyp stop d := by
  classical
  obtain ⟨pre,neg,g,hs,sz,hcl,cc,hu,hp,hg⟩ := h
  by_cases e : stop
  · exact ⟨prepFactor hyp pre,pre,neg,fun _ => rfl,fun hn => (hn e).elim⟩
  exact ⟨fullFactor hyp pre g sz cc,pre,neg,fun h => (e h).elim,
    fun _ => ⟨g,sz,cc,hs,hcl,hu,hp,hg,rfl⟩⟩

variable {A : GroundScale κ 0} {S : Set (Index κ)}
  {gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a}

def OnSites (A : GroundScale κ 0) (S : Set (Index κ))
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (d : ∀ i, Factor (A.ν i)) : Prop :=
  ∀ i, Ending (block_hyp (A.regular i) gch) (i ∈ S) (d i)

theorem OnSites.mixed {d : ∀ i, Factor (A.ν i)} (s : OnSites A S gch d) :
    Mixed A S gch d := by
  constructor
  · intro i
    obtain ⟨pre,_,hs,hg⟩ := s i
    by_cases hi : i ∈ S
    · rw [hs hi]
      exact power_separated pre.2.2.2.2.1.1
    obtain ⟨g,sz,cc,_,_,_,hp,_,e⟩ := hg hi
    rw [e]
    exact power_separated hp.1
  · intro i hi
    obtain ⟨pre,neg,hs,_⟩ := s i
    rw [hs hi]
    exact tables_lower (A.regular i).aleph0_le neg.1
  · intro i hi
    obtain ⟨pre,_,_,hg⟩ := s i
    obtain ⟨g,sz,cc,_,_,hu,_,_,e⟩ := hg hi
    rw [e]
    exact universal_upper hu

theorem on_sites (A : GroundScale κ 0) (S : Set (Index κ))
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (blocks : ∀ i, IU1635.LockedBlock (succ (A.ν i)) (succ (succ (A.ν i))) (A.ν i)) :
    ∃ d, OnSites A S gch d ∧ Mixed A S gch d := by
  choose d h using fun i => ending_exists (block_hyp (A.regular i) gch) (i ∈ S) (blocks i)
  exact ⟨d,h,OnSites.mixed h⟩

#check on_sites
#print axioms on_sites
end MixedBV
