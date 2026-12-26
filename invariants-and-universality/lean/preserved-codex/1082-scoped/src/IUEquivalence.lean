import IUReadout

/-!
# Borelness and countability of the actual same-extension relation

Equality is checked on all the elements of the two ZF sets. The induction
uses every ground name, including names that do not evaluate to reals.
-/

noncomputable section
namespace IU1082
open IUActualGroundForcing ZFSet MeasureTheory
open InvariantsUniversality.JPCube (Cantor)

section Activated

variable {Ω I J : Type*} [MeasurableSpace Ω] [Countable I] [Countable J]
    (X Y : Ω → ZFSet.{0}) (s : I → Set Ω) (t : J → Set Ω)
    (v : I → Ω → ZFSet.{0}) (w : J → Ω → ZFSet.{0})
    (hX : ∀ p z, z ∈ X p ↔ ∃ i, p ∈ s i ∧ z = v i p)
    (hY : ∀ p z, z ∈ Y p ↔ ∃ j, p ∈ t j ∧ z = w j p)
    (hs : ∀ i, MeasurableSet (s i)) (ht : ∀ j, MeasurableSet (t j))
    (hv : ∀ i j, MeasurableSet {p | v i p = w j p})

include hX hY hs ht hv

private theorem subset_borel : MeasurableSet {p | X p ⊆ Y p} := by
  have e : {p | X p ⊆ Y p} =
      ⋂ i, (s i)ᶜ ∪ ⋃ j, t j ∩ {p | v i p = w j p} := by
    apply Set.ext
    intro p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
      Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h i
      by_cases hi : p ∈ s i
      · exact .inr ((hY p _).mp (h ((hX p _).mpr ⟨i, hi, rfl⟩)))
      · exact .inl hi
    · intro h z hz
      obtain ⟨i, hi, rfl⟩ := (hX p z).mp hz
      exact (hY p _).mpr ((h i).resolve_left (not_not.mpr hi))
  rw [e]
  exact MeasurableSet.iInter fun i => (hs i).compl.union
    (MeasurableSet.iUnion fun j => (ht j).inter (hv i j))

/-- Two countably indexed families of active entries agree precisely when every
active entry on each side has an equal active counterpart on the other. -/
private theorem eq_borel : MeasurableSet {p | X p = Y p} := by
  have e : {p | X p = Y p} = {p | X p ⊆ Y p} ∩ {p | Y p ⊆ X p} := by
    apply Set.ext
    intro p
    exact ⟨fun h => by
      change X p = Y p at h
      rw [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, h]
      exact ⟨fun _ h => h, fun _ h => h⟩,
      fun h => ZFSet.ext fun _ => ⟨fun h' => h.1 h', fun h' => h.2 h'⟩⟩
  rw [e]
  apply (subset_borel X Y s t v w hX hY hs ht hv).inter
  apply subset_borel Y X t s w v hY hX ht hs
  intro j i
  simpa only [eq_comm] using hv i j

end Activated

namespace RandomModel
variable {M : ZFSet.{0}} (A : RandomModel M)

private abbrev Children (σ : ZFSet.{0}) :=
  {i : ↥M × A.P.Conditions // pair i.1.val i.2.val ∈ σ}

private theorem child_description {σ : ZFSet.{0}} (hσ : σ ∈ M) (x : Cantor) (z : ZFSet.{0}) :
    z ∈ val A.P (A.G x) σ ↔ ∃ i : A.Children σ,
      x ∈ (A.rep i.val.2).denote ∧ z = val A.P (A.G x) i.val.1.val := by
  rw [mem_val]
  constructor
  · rintro ⟨ρ,p,h,hp,he⟩
    exact ⟨⟨(⟨ρ,A.P.child_mem hσ h⟩,p),h⟩,hp,he⟩
  · rintro ⟨i,hp,he⟩
    exact ⟨_,_,i.property,hp,he⟩

/-- The two valuations may use distinct inputs. Rank decreases on the first
name when the two active child entries are compared. -/
theorem val_eq_borel {σ τ : ZFSet.{0}} (hσ : σ ∈ M) (hτ : τ ∈ M) :
    MeasurableSet {p : Cantor × Cantor | val A.P (A.G p.1) σ = val A.P (A.G p.2) τ} := by
  let : Countable (↥M) := A.count
  let : Countable A.P.Conditions := Function.Injective.countable
    (f := fun t : A.P.Conditions => (⟨t.val, A.P.down A.P.carrier_mem t.property⟩ : ↥M))
    (fun _ _ e => Subtype.ext (congrArg (fun u : ↥M => u.val) e))
  exact eq_borel
    (fun p : Cantor × Cantor => val A.P (A.G p.1) σ)
    (fun p => val A.P (A.G p.2) τ)
    (fun i : A.Children σ => Prod.fst ⁻¹' (A.rep i.val.2).denote)
    (fun j : A.Children τ => Prod.snd ⁻¹' (A.rep j.val.2).denote)
    (fun i p => val A.P (A.G p.1) i.val.1.val)
    (fun j p => val A.P (A.G p.2) j.val.1.val)
    (fun p => A.child_description hσ p.1)
    (fun p => A.child_description hτ p.2)
    (fun i => measurable_fst (A.rep i.val.2).measurable)
    (fun j => measurable_snd (A.rep j.val.2).measurable)
    (fun i j => val_eq_borel i.val.1.property j.val.1.property)
termination_by σ.rank
decreasing_by exact child_rank i.property

private abbrev Names := {i : ↥M // HereditaryName A.P i.val}

private theorem ext_description (x : Cantor) (z : ZFSet.{0}) :
    z ∈ A.ext x ↔ ∃ i : A.Names, True ∧ z = val A.P (A.G x) i.val.val := by
  rw [RandomModel.ext, extension, ZFSet.mem_range]
  exact ⟨fun ⟨i,h⟩ => ⟨i,trivial,h.symm⟩, fun ⟨i,_,h⟩ => ⟨i,h.symm⟩⟩

theorem ext_eq_borel : MeasurableSet {p : Cantor × Cantor | A.ext p.1 = A.ext p.2} := by
  let : Countable (↥M) := A.count
  exact eq_borel (fun p : Cantor × Cantor => A.ext p.1) (fun p => A.ext p.2)
    (fun _ : A.Names => Set.univ) (fun _ : A.Names => Set.univ)
    (fun i p => val A.P (A.G p.1) i.val.val)
    (fun j p => val A.P (A.G p.2) j.val.val)
    (fun p => A.ext_description p.1) (fun p => A.ext_description p.2)
    (fun _ => MeasurableSet.univ) (fun _ => MeasurableSet.univ)
    (fun i j => A.val_eq_borel i.val.property j.val.property)

theorem E_borel : MeasurableSet {p : Cantor × Cantor | A.E p.1 p.2} := by
  have h := R_measurable M A.count
  exact (measurable_fst h).inter ((measurable_snd h).inter A.ext_eq_borel)

theorem E_countable (hM : ModelsGround M) (x : Cantor) : {y | A.E x y}.Countable := by
  obtain ⟨θ,_,h,_⟩ := A.bank (truth_of_models A.P hM)
  apply (Set.countable_range fun i => θ i x).mono
  rintro y ⟨hx,hy,he⟩
  exact (h x y hx).mp (he.symm ▸ A.self_mem hy)

theorem E_equivalence : Equivalence (fun x y : R M => A.E x.val y.val) where
  refl x := ⟨x.property,x.property,rfl⟩
  symm := fun h => ⟨h.2.1,h.1,h.2.2.symm⟩
  trans := fun h k => ⟨h.1,k.2.1,h.2.2.trans k.2.2⟩

end RandomModel
end IU1082
