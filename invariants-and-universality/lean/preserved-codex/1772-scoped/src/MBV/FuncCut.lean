import MBV.HeadFunctions
import MBV.Bank

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1300000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround SparseSpectrum

def FunctionBank (P X Y : Type u) [Preorder P] (a : Cardinal.{u}) : Prop :=
  ∃ T : Set (X → Y → PosetRO P), #T ≤ a ∧ (∀ g ∈ T, Functional g) ∧
    ∀ f, Functional f → ∀ p : P, ∃ q ≤ p, ∃ g ∈ T,
      ∀ x y, condition q ⊓ f x y = condition q ⊓ g x y

theorem function_all {P X Y : Type u} [Preorder P] {a : Cardinal.{u}}
    (h : #{f : X → Y → PosetRO P // Functional f} ≤ a) : FunctionBank P X Y a :=
  ⟨{f | Functional f},h,fun _ hf => hf,fun f hf p => ⟨p,le_rfl,f,hf,fun _ _ => rfl⟩⟩

section
variable {P Q X Y : Type u} [Preorder P] [Preorder Q]
variable {f : X → Y → PosetRO P}

theorem Functional.map_orderIso (h : Functional f) (e : PosetRO P ≃o PosetRO Q) :
    Functional (fun x y => e (f x y)) := by
  constructor
  · intro x
    rw [← e.map_iSup,h.1,e.map_top]
  · intro x y z hn
    rw [disjoint_iff,← e.map_inf,disjoint_iff.1 (h.2 x y z hn),e.map_bot]

/-- Lifting the head tables to the whole product preserves totality
and disjointness with no restriction on the sizes of their ranges. -/
theorem Functional.cylinder (h : Functional f) :
    Functional (fun x y => Bank.cylinder (Q := Q) (f x y)) := by
  constructor
  · intro x
    apply eq_top_of_all_roSet
    intro p
    rw [roSet_iSup]
    intro q _
    have ht : q.1 ∈ roSet (⨆ y, f x y) := (h.1 x).symm ▸ roSet_top q.1
    obtain ⟨s,hs,y,hy⟩ := (roSet_iSup _ _).1 ht q.1 le_rfl
    exact ⟨(s,q.2),⟨hs,le_rfl⟩,y,hy⟩
  · intro x y z hn
    apply disjoint_iff_inf_le.2
    intro p hp
    have he : p.1 ∈ roSet (f x y ⊓ f x z) := hp
    rw [disjoint_iff.1 (h.2 x y z hn)] at he
    exact (roSet_bot _ he).elim
end

/-- One tail condition suffices to read the entire function in
the strict head. Count just the functional head matrices. -/
theorem function_cut {κ₀ θ : Cardinal.{u}} (hκ : κ₀.IsSingular)
    (A : SparseSpectrum.GroundScale κ₀ θ) (d : ∀ i, Factor (A.ν i))
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (i : SparseSpectrum.Index κ₀) {X Y : Type u} {a : Cardinal.{u}} (hx : #X < A.ν i)
    (hs : #{f : X → Y → PosetRO ((j : Iio i) → (d j).carrier) // Functional f} ≤ a) :
    FunctionBank (ProductOrder d) X Y a := by
  let H := (j : Iio i) → (d j).carrier
  let T := (j : Ici i) → (d j).carrier
  let E : ProductOrder d ≃o H × T := EastonGround.splitAt (fun j => (d j).carrier) i
  let read : PosetRO (H × T) ≃o PosetRO (ProductOrder d) :=
    denseROIso E (fun _ _ => E.le_iff_le) (fun z => ⟨E.symm z,(E.apply_symm_apply z).le⟩)
  let S := {g : X → Y → PosetRO H // Functional g}
  let extend (g : S) (x : X) (y : Y) := read (Bank.cylinder (g.val x y))
  refine ⟨range extend,mk_range_le.trans hs,?_,?_⟩
  · rintro _ ⟨g,rfl⟩
    exact (g.property.cylinder (Q := T)).map_orderIso read
  intro f hf p
  let F (x : X) (y : Y) := read.symm (f x y)
  have hF : Functional F := hf.map_orderIso read.symm
  obtain ⟨q,hq,G,hGt,hGu,hG⟩ := ro_short_at_actual_cut hκ A (fun j => (d j).carrier)
    (fun j => (d j).D) (fun j => (d j).dense)
    (fun j => (d j).denseClosed) (fun j => (d j).size) gch i hx F hF.1 hF.2 (E p).2
  let r := E.symm ((E p).1,q)
  have hr : E r = ((E p).1,q) := E.apply_symm_apply _
  have hrp : r ≤ p := E.le_iff_le.1 (hr.trans_le (show ((E p).1,q) ≤ E p from ⟨le_rfl,hq⟩))
  let g : S := ⟨G,hGt,hGu⟩
  refine ⟨r,hrp,extend g,mem_range_self g,fun x y => Bank.local_eq r _ _ ?_⟩
  intro s hs'
  have hst : (E s).2 ≤ q :=
    (show E s ≤ ((E p).1,q) from (E.monotone hs').trans_eq hr).2
  have he : s ∈ roSet (f x y) ↔ E s ∈ roSet (F x y) := by
    change s ∈ roSet (f x y) ↔ s ∈ roSet (read (read.symm (f x y)))
    rw [read.apply_symm_apply]
  exact he.trans (hG x y (E s).1 (E s).2 hst)

#print axioms function_all
#print axioms Functional.map_orderIso
#print axioms Functional.cylinder
#print axioms function_cut
end MixedBV
end
