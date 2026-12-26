import MixedSameSites

/-! Full support makes it possible to realize *all* selected prefix
refinements in one condition. Neither a bound on their number nor
stabilization of their support at some earlier stage is assumed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Order Cardinal Ordinal EastonGround EastonBV EastonBV.Name
open SparseSpectrum MixedSupport MixedSupport.Gate
open DeltaCount (Stage)
variable {κ : Cardinal.{u}} {A : GroundScale κ 0} {S : Set (Index κ)}
  {d : ∀ i, Factor (A.ν i)}
  {gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a}

/-- A reference to the exact factor already chosen at i, with its
earlier guest and actual chain. No density or new block is a field. -/
structure Reference (A : GroundScale κ 0)
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (d : ∀ i, Factor (A.ν i)) (i : Index κ) where
  pre : IU1635.Preparation (succ (A.ν i)) (succ (succ (A.ν i))) (A.ν i)
  g : IU1635.Gates (succ (succ (A.ν i))) (A.ν i)
  sz : g.Size
  cc : g.CC
  same : d i = fullFactor (block_hyp (A.regular i) gch) pre g sz cc
  F : Realization g

def Reference.project {i : Index κ} (r : Reference A gch d i) :
    Projection (ProductOrder d) r.g.Full := atSite d i r.same

theorem references (s : OnSites A S gch d) :
    Nonempty (∀ i : (Sᶜ : Set (Index κ)), Reference A gch d i.val) := by
  suffices h : ∀ i : (Sᶜ : Set (Index κ)), Nonempty (Reference A gch d i.val) from
    ⟨fun i => Classical.choice (h i)⟩
  intro i
  obtain ⟨pre,_,_,h⟩ := s i.val
  obtain ⟨g,sz,cc,hs,_,_,_,_,e⟩ := h i.property
  obtain ⟨F⟩ := signed_iff.mp hs
  exact ⟨pre,g,sz,cc,e,F⟩

theorem simultaneous_sources (hκ : κ.IsSingular)
    (r : ∀ i : (Sᶜ : Set (Index κ)), Reference A gch d i.val)
    (cap : ∀ i, Captures (r i).F)
    (I : ∀ i : (Sᶜ : Set (Index κ)), Set (Stage (succ (succ (A.ν i.val)))))
    (hI : ∀ i, IsLowerSet (I i)) (p : ProductOrder d) :
    ∃ q ≤ p, (∀ i ∈ S, q i = p i) ∧
      ∀ i : (Sᶜ : Set (Index κ)),
        let π := (r i).project
        Witnesses (r i).F (read (r i).g (hI i) (π.read q)) ∧
          ∀ t ∈ upperBounds (I i), slice t (π.read q).val.2 = slice t (π.read p).val.2 := by
  classical
  have hδ : ℵ₀ ≤ κ.ord.cof :=
    Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 (isSuccLimit_ord hκ.aleph0_le))
  choose v hv hw ht using fun i =>
    lifted_stages (A.regular i.val) (hδ.trans_lt (A.width i.val))
      (fun a ha _ => gch a ha) (r i).cc (r i).F (cap i) (r i).project p (hI i)
  let q : ProductOrder d := fun i => if e : i ∈ Sᶜ then v ⟨i,e⟩ i else p i
  have hq (i : (Sᶜ : Set (Index κ))) : q i.val = v i i.val := dite_eq_left i.property
  refine ⟨q,?_,fun i hi => dite_eq_right (show i ∉ Sᶜ from fun he => he hi),?_⟩
  · intro i
    by_cases e : i ∈ Sᶜ
    · exact (hq ⟨i,e⟩).trans_le (hv _ i)
    exact (dite_eq_right e).le
  intro i
  have h : (r i).project.read q = (r i).project.read (v i) :=
    congrArg (transport (r i).same) (hq i)
  dsimp only
  rw [h]
  exact ⟨hw i,ht i⟩

#print axioms references
#print axioms simultaneous_sources
end MixedBV
