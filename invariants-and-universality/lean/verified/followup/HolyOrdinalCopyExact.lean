module
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Order.Hom.Set
public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section
open scoped Classical Cardinal
open Ordinal Order
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem holy_subset_type_le {V : Type u} [LinearOrder V] [WellFoundedLT V]
    {S T : Set V} (h : S ⊆ T) : typeLT S ≤ typeLT T :=
  (RelEmbedding.ofMonotone (r := (· < ·)) (s := (· < ·))
    (fun x : S => (⟨x.val,h x.property⟩ : T)) (fun _ _ hx => hx)).ordinal_type_le

def holy_top_insert_orderIso {V : Type u} [LinearOrder V] (S : Set V) (y : V)
    (hy : ∀ x ∈ S, x < y) : WithTop S ≃o (insert y S : Set V) := by
  let f : WithTop S → (insert y S : Set V) :=
    WithTop.recTopCoe ⟨y,Set.mem_insert _ _⟩ (fun x => ⟨x.val,Set.mem_insert_of_mem y x.property⟩)
  have hm : StrictMono f := by
    intro a b h
    induction a using WithTop.recTopCoe with
    | top => exact False.elim (not_lt_of_ge le_top h)
    | coe a =>
      induction b using WithTop.recTopCoe with
      | top => exact hy a.val a.property
      | coe b =>
        change a < b
        exact WithTop.coe_lt_coe.mp h
  have hs : Function.Surjective f := by
    intro x
    rcases Set.mem_insert_iff.mp x.property with he | hx
    · exact ⟨⊤,Subtype.ext he.symm⟩
    · exact ⟨(⟨x.val,hx⟩ : S),rfl⟩
  exact StrictMono.orderIsoOfSurjective f hm hs

theorem holy_top_insert_type {V : Type u} [LinearOrder V] [WellFoundedLT V] (S : Set V) (y : V)
    (hy : ∀ x ∈ S, x < y) : typeLT (insert y S : Set V) = typeLT S + 1 :=
  (Ordinal.type_eq.mpr ⟨(holy_top_insert_orderIso S y hy).symm.toRelIsoLT⟩).trans
    Ordinal.type_lt_withTop

theorem holy_limit_insert_forces_last {V : Type u} [LinearOrder V] [WellFoundedLT V]
    {S : Set V} {y : V} {δ : Ordinal.{u}} (hy : y ∉ S) (hδ : IsSuccLimit δ) (hS : typeLT S = δ)
    (hNew : typeLT (insert y S : Set V) = δ+1) : ∀ x ∈ S, x < y := by
  intro x hx
  by_contra hn
  have hxy : y < x := (lt_or_eq_of_le (le_of_not_gt hn)).resolve_right (fun he => hy (he ▸ hx))
  have : NoMaxOrder S := isSuccPrelimit_type_lt_iff.mp (hS.symm ▸ hδ.isSuccPrelimit)
  have : NoMaxOrder (insert y S : Set V) := ⟨fun z => by
    rcases Set.mem_insert_iff.mp z.property with hz | hz
    · exact ⟨⟨x,Set.mem_insert_of_mem _ hx⟩,by change z.val < x; rw [hz]; exact hxy⟩
    · obtain ⟨w,hw⟩ := exists_gt (⟨z.val,hz⟩ : S)
      exact ⟨⟨w.val,Set.mem_insert_of_mem _ w.property⟩,hw⟩⟩
  have h := isSuccPrelimit_type_lt (α:=(insert y S : Set V))
  rw [hNew] at h
  exact (not_isSuccPrelimit_add_one δ h)

def HolyOrdinalSplitting {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (c : Cardinal.{u}) (G : SimpleGraph V) : Prop :=
  Cardinal.mk V = c ∧ ∀ v, typeLT (G.neighborSet v) ≤ c.ord

def HolyLoti {V W : Type u} [LinearOrder V] [WellFoundedLT V] [LinearOrder W] [WellFoundedLT W]
    (G : SimpleGraph V) (f : V ≃ W) : Prop :=
  ∀ v, typeLT (f '' G.neighborSet v : Set W) = typeLT (G.neighborSet v)

def HolyLotiStar {V W : Type u} [LinearOrder V] [WellFoundedLT V] [LinearOrder W] [WellFoundedLT W]
    (G : SimpleGraph V) (f : V ≃ W) : Prop :=
  ∀ v, typeLT ((f '' G.neighborSet v) ∩ Set.Iio (f v) : Set W) =
    typeLT (G.neighborSet v ∩ Set.Iio v : Set V) ∧
    typeLT ((f '' G.neighborSet v) ∩ Set.Ioi (f v) : Set W) =
    typeLT (G.neighborSet v ∩ Set.Ioi v : Set V)

#print axioms holy_limit_insert_forces_last
end
end IU.Root.Ch17.JointGroups
