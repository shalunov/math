import FamilyReduction1794

/-! First representatives in any transitive ordinal. This uses only
well-founded membership, without an ambient choice function in the extension. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

variable {T S Q i j A : Obj.{u}}

structure OrdinalDomain (Q : Obj.{u}) : Prop where
  trans : Trans Q
  linear : ∀ x ∈ Q, ∀ y ∈ Q, x ∈ y ∨ x.Equiv y ∨ y ∈ x

theorem ordinal_member (τ : Ordinal.{u+1}) (x : Obj.{u}) :
    x ∈ ordPreset τ ↔ ∃ β < τ, x.Equiv (ordPreset β) := by
  rw [(ordinal_enum τ).all]
  constructor
  · exact fun ⟨i,h⟩ => ⟨_,i.toOrd.property,h⟩
  · rintro ⟨β,h,e'⟩
    refine ⟨Ordinal.ToType.mk ⟨β,h⟩,?_⟩
    unfold ordLabel Ordinal.ToType.toOrd
    rw [OrderIso.symm_apply_apply]
    exact e'

theorem ordinal_domain (τ : Ordinal.{u+1}) : OrdinalDomain (ordPreset τ) := by
  constructor
  · intro x hx y hy
    obtain ⟨β,hβ,ex⟩ := (ordinal_member _ _).mp hx
    obtain ⟨γ,hγ,ey⟩ := (ordinal_member _ _).mp ((PSet.Mem.congr_right ex).mp hy)
    exact (ordinal_member _ _).mpr ⟨_,hγ.trans hβ,ey⟩
  · intro x hx y hy
    obtain ⟨β,_,ex⟩ := (ordinal_member _ _).mp hx
    obtain ⟨γ,_,ey⟩ := (ordinal_member _ _).mp hy
    rcases lt_trichotomy β γ with h|rfl|h
    · exact .inl ((PSet.Mem.congr_right ey).mpr ((ordinal_member _ _).mpr ⟨_,h,ex⟩))
    · exact .inr (.inl (ex.trans ey.symm))
    · exact .inr (.inr ((PSet.Mem.congr_right ex).mpr ((ordinal_member _ _).mpr ⟨_,h,ey⟩)))

def First (j x y : Obj.{u}) := pairSet x y ∈ j ∧ ∀ z ∈ x, ¬pairSet z y ∈ j

theorem first_test (L : Bound V C R g e k T S) :
    Test V C g T k (fun v => First (v 4) (v 5) (v 6)) :=
  L.andTest (L.edgeTest 4 5 6) (L.allTest 5 7 (L.notTest (L.edgeTest 4 7 6)))

theorem OrdinalDomain.first (d : OrdinalDomain Q)
    (h : ∃ x ∈ Q, pairSet x y ∈ j) : ∃ x ∈ Q, First j x y := by
  obtain ⟨x,⟨hx,e'⟩,m⟩ := PSet.mem_wf.has_min {x : Obj.{u} | x ∈ Q ∧ pairSet x y ∈ j} h
  exact ⟨_,hx,e',fun _ hz he => m _ ⟨d.trans hx hz,he⟩ hz⟩

theorem OrdinalDomain.unique (d : OrdinalDomain Q) (hx : x ∈ Q) (hz : z ∈ Q)
    (h : First j x y) (h' : First j z y) : x.Equiv z := by
  rcases d.linear x hx z hz with he|he|he
  · exact (h'.2 _ he h.1).elim
  · exact he
  · exact (h.2 _ he h'.1).elim

def Closed (Q S i j A : Obj.{u}) :=
  ∀ x ∈ A, ∃ y ∈ S, First j x y ∧ ∀ z ∈ Q, pairSet z y ∈ i → z ∈ A

theorem closed_test (L : Bound V C R g e k T S) :
    Test V C g T k (fun v => Closed (v 1) (v 2) (v 3) (v 4) (v 0)) :=
  L.allTest 0 5 (L.someTest 2 6 (L.andTest (first_test L)
    (L.allTest 1 7 (L.impTest (L.edgeTest 3 7 6) (L.memTest 7 0)))))

def Switch (i j A x y : Obj.{u}) :=
  (x ∈ A ∧ First j x y) ∨ (x ∉ A ∧ pairSet x y ∈ i)

theorem switch_test (L : Bound V C R g e k T S) :
    Test V C g T k (fun v => ∃ u ∈ v 0, ∃ x ∈ u, ∃ y ∈ u, (v 0).Equiv (pairSet x y) ∧
      Switch (v 3) (v 4) (v 1) x y) :=
  L.someTest 0 2 (L.someTest 2 5 (L.someTest 2 6 (L.andTest (L.pairTest 0 5 6)
    (L.orTest (L.andTest (L.memTest 5 1) (first_test L))
      (L.andTest (L.notTest (L.memTest 5 1)) (L.edgeTest 3 5 6))))))

end IU1794.Extension.Internal.Ordinary.Total
end
