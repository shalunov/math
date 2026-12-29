import G53Active
import G53Records

/-!
Finite endpoint sets from finite section data on active vertices.
After the action on a level and the section cosets are fixed, differences
are products of rigid elements at inactive vertices. Every intermediate
endpoint still has the same inactive vertices at this level.
-/
noncomputable section
namespace G53
open Set
universe u

namespace Inactive

def Delta (m : ℕ) (I : Set Node) (g : Γ) : Prop :=
  ∀ v : Node, v.length = m → run g v = v ∧ sec g v ∈ K ∧ (v ∉ I → sec g v = 1)

theorem inv_at (k : Γ) (v : Node) : sec k⁻¹ (run k v) = (sec k v)⁻¹ := by
  apply (inv_eq_of_mul_eq_one_left _).symm
  rw [← sec_mul,inv_mul_cancel,sec_one]

theorem factor {m : ℕ} {v : Node} {I : Set Node} {g : Γ} (lv : v.length = m)
    (p : Delta m (insert v I) g) : ∃ k r, Rigid v k ∧ Delta m I r ∧ g = k*r := by
  obtain ⟨k,hk,e⟩ := rigid_realize v (sec g v) (p v lv).2.1
  refine ⟨k,k⁻¹*g,hk,?_,(mul_inv_cancel_left k g).symm⟩
  intro w hw
  have l := hw.trans lv.symm
  have rb := run_back k w
  have sc := inv_at k w
  rw [hk.2.1 w l] at rb sc
  rw [run_mul,sec_mul,(p w hw).1,rb,sc]
  refine ⟨rfl,?_⟩
  by_cases he : w = v
  · subst w
    rw [e,inv_mul_cancel]
    exact ⟨K.one_mem,fun _ => rfl⟩
  · rw [hk.2.2 w l he,inv_one,one_mul]
    exact ⟨(p w hw).2.1,fun n => (p w hw).2.2 (by simp [he,n])⟩

theorem finite {X : Type u} [MulAction Γ X] (x : X) (m : ℕ) {I : Set Node} (fi : I.Finite)
    (hi : ∀ v ∈ I, v.length = m ∧ ¬ active x v) :
    ((fun g : Γ => g • x) '' {g | Delta m I g}).Finite := by
  induction I, fi using Set.Finite.induction_on with
  | empty =>
    apply (Set.finite_singleton x).subset
    rintro _ ⟨g,hg,rfl⟩
    change Delta m ∅ g at hg
    have e : g = 1 := Rigid.level_ext m
      (fun w hw => (hg w hw).1.trans (run_one w).symm)
      (fun w hw => ((hg w hw).2.2 (by simp)).trans (sec_one w).symm)
    change g • x = x
    rw [e,one_smul]
  | @insert v I _ _ ih =>
    obtain ⟨lv,n⟩ := hi v (mem_insert _ _)
    have hf := ih (fun w hw => hi w (mem_insert_of_mem v hw))
    have allfin : ∀ y ∈ (fun g : Γ => g • x) '' {g | Delta m I g},
        (orbitAt y v).Finite := by
      rintro _ ⟨r,hr,rfl⟩
      change Delta m I r at hr
      have t := active_move r x v
      rw [(hr v lv).1] at t
      exact Classical.byContradiction (fun a => n (t.mp a))
    apply (hf.biUnion allfin).subset
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨k,r,hk,hr,rfl⟩ := factor (I:=I) (g:=g) lv hg
    change (k*r) • x ∈ _
    rw [mul_smul]
    exact Set.mem_biUnion (x:=r • x) ⟨r,hr,rfl⟩ ⟨k,hk,rfl⟩

end Inactive

/-- On a fixed level, only sections at active vertices need range over finite sets. -/
theorem endpoints_finite {X : Type u} [MulAction Γ X] (x : X) (m : ℕ) (S : Set Γ)
    (hs : ∀ v : Node, v.length = m → active x v → ((fun g => sec g v) '' S).Finite) :
    ((fun g : Γ => g • x) '' S).Finite := by
  classical
  let L := {v : Node | v.length = m}
  have fl : L.Finite := finite_level m
  let : Finite ↥L := fl.to_subtype
  let I := {v ∈ L | ¬ active x v}
  have fi : I.Finite := fl.sep (fun v => ¬ active x v)
  have fd := Inactive.finite x m fi (fun _ hv => hv)
  obtain ⟨D,fD,rep⟩ := cosets
  let q := QuotientGroup.mk' K
  have qc (g : Γ) : q g ∈ q '' D := by
    obtain ⟨r,hr,hrg⟩ := rep g
    exact ⟨r,hr,QuotientGroup.eq.mpr hrg⟩
  let key (g : Γ) (v : ↥L) :=
    (run g v.val, if active x v.val then sec g v.val else 1, q (sec g v.val))
  have pf (v : ↥L) : ((fun g => key g v) '' S).Finite := by
    have ft : ((fun g : Γ => if active x v.val then sec g v.val else 1) '' S).Finite := by
      by_cases h : active x v.val
      · simpa only [ite_eq_left h] using hs _ v.property h
      · apply (Set.finite_singleton (1 : Γ)).subset
        rintro _ ⟨g,_,rfl⟩
        exact ite_eq_right h
    apply (fl.prod (ft.prod (fD.image q))).subset
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨(run_length _ _).trans v.property,⟨g,hg,rfl⟩,qc _⟩
  have fk : (key '' S).Finite := by
    apply (Set.Finite.pi' pf).subset
    rintro _ ⟨g,hg,rfl⟩ v
    exact ⟨g,hg,rfl⟩
  apply image_records _ key fk
  intro g _
  refine ⟨_,fd.image (fun y => g • y),?_⟩
  intro h _ e
  have p : Inactive.Delta m I (g⁻¹*h) := by
    intro v hv
    have E := congrFun e (⟨v,hv⟩ : ↥L)
    simp only [key,Prod.mk.injEq] at E
    rw [run_mul,sec_mul,E.1,run_back,Inactive.inv_at]
    refine ⟨rfl,QuotientGroup.eq.mp E.2.2.symm,?_⟩
    intro n
    have ha : active x v := Classical.byContradiction (fun k => n ⟨hv,k⟩)
    have s : sec h v = sec g v := by simpa only [ite_eq_left ha] using E.2.1
    rw [s,inv_mul_cancel]
  exact ⟨(g⁻¹*h) • x,⟨_,p,rfl⟩,by
    change g • ((g⁻¹*h) • x) = h • x
    rw [← mul_smul,mul_inv_cancel_left]⟩

/-- Activity has no terminal vertices, even in a nonfree action. -/
theorem active_children {X : Type u} [MulAction Γ X] (x : X) (v : Node) :
    active x v ↔ active x (v ++ [false]) ∨ active x (v ++ [true]) := by
  constructor
  · intro hv
    by_contra n
    apply hv
    apply endpoints_finite x (v.length + 1) {g | Rigid v g}
    intro w hw a
    obtain ⟨u,i,rfl⟩ : ∃ u : Node, ∃ i : Bool, w = u ++ [i] := by
      induction w using List.reverseRecOn with
      | nil => simp at hw
      | append_singleton u i _ => exact ⟨u,i,rfl⟩
    have hu : u.length = v.length := by simpa using hw
    have e : u ≠ v := by
      rintro rfl
      exact n (by cases i; exact Or.inl a; exact Or.inr a)
    apply (Set.finite_singleton (1 : Γ)).subset
    rintro _ ⟨g,hg,rfl⟩
    change Rigid v g at hg
    change sec g (u ++ [i]) = 1
    rw [sec_append,hg.2.2 u hu e,sec_one]
  · exact fun h => Or.elim h (active_down x ⟨[false],rfl⟩) (active_down x ⟨[true],rfl⟩)

end G53
