import ExactFamily

/-! The prior external formulation needs exactly downward correctness
for cofinality omega through the endpoint. Detect necessity on singletons. -/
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


theorem singleton_tip (i : Set.Iic δ) :
    ¬ AccPt i (Filter.principal ({i} : Set (Set.Iic δ))) := by
  intro h
  obtain ⟨pos,cof⟩ := reaches_iff.mp (subspace.mp h)
  obtain ⟨_,⟨j,hj,rfl⟩,_,lt⟩ := cof 0 pos
  obtain rfl := Set.mem_singleton_iff.mp hj
  exact lt_irrefl _ lt

theorem closed_singleton (i : Set.Iic δ) :
    closedSet ({i} : Set (Set.Iic δ)) = ({ord i.val} : ZFSet.{u}) := by
  ext z
  rw [ZFSet.mem_singleton]
  constructor
  · intro h
    obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp h
    exact congrArg (fun p : Set.Iic δ => ord p.val) (Set.mem_singleton_iff.mp j.property)
  · rintro rfl
    exact (set_decode _ _).mpr (Set.mem_singleton _)

theorem choices_iff (W : Space M) (hyp : Hyp M (ord δ) L)
    (s : Scale M (ord δ) L V) :
    Choices M δ ↔ ∀ i : Set.Iic δ, i.val.cof = Cardinal.aleph0 → Cof M (ord i.val) Ω := by
  constructor
  · intro choices i cf
    have hm : closedSet ({i} : Set (Set.Iic δ)) ∈ M := by
      rw [closed_singleton]
      exact singleton_mem W (code_mem W hyp.index i.property)
    have h : Admissible ({i} : Set (Set.Iic δ)) := by
      refine ⟨isClosed_singleton,?_⟩
      rintro _ ⟨⟩ _
      exact cf
    obtain ⟨A,eq⟩ := (ground_range W hyp.index (choices.obtain_ladders W hyp.index) _).mpr ⟨hm,h⟩
    have g := forward_ground W hyp.index A
    rw [eq] at g
    exact g.2.2 ⟨i,Set.mem_singleton _,singleton_tip i⟩
  · intro cor
    left
    intro C hc h
    have g : GroundClosed M C :=
      ⟨hc,h.1,fun p => cor _ (h.2 _ p.property.1 p.property.2)⟩
    obtain ⟨F,m⟩ := collect_ladders W hyp s g
    exact ⟨F,m.1⟩

theorem exact_scope (W : Space M) (hyp : Hyp M (ord δ) L) (s : Scale M (ord δ) L V) :
    (∀ C : Set (Set.Iic δ), GroundClosed M C ↔ closedSet C ∈ M ∧ Admissible C) ↔
    ∀ i : Set.Iic δ, i.val.cof = Cardinal.aleph0 → Cof M (ord i.val) Ω := by
  rw [← choices_iff W hyp s]
  constructor
  · intro e
    left
    intro C hm hc
    obtain ⟨F,k⟩ := collect_ladders W hyp s ((e C).mpr ⟨hm,hc⟩)
    exact ⟨F,k.1⟩
  · intro h C
    rw [← ground_equivalence W hyp s]
    exact ground_range W hyp.index (h.obtain_ladders W hyp.index) _

end ClosedSites.Shared
end
