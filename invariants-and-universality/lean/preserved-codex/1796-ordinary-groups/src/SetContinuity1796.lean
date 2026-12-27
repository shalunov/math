import OpenRefinement1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

def HausdorffSet (X T : SetObj.{u}) :=
  ∀ x ∈ X, ∀ y ∈ X, ¬PSet.Equiv x y →
    ∃ V ∈ T, ∃ W ∈ T, x ∈ V ∧ y ∈ W ∧ ∀ z ∈ V, z ∉ W

def ContinuousProduct (X T R : SetObj.{u}) :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z, MulAt R x y z → ∀ O ∈ T, z ∈ O →
    ∃ V ∈ T, ∃ W ∈ T, x ∈ V ∧ y ∈ W ∧
      ∀ a ∈ V, ∀ b ∈ W, ∀ c, MulAt R a b c → c ∈ O

def ContinuousInverse (X T I : SetObj.{u}) :=
  ∀ x ∈ X, ∀ y, InvAt I x y → ∀ O ∈ T, y ∈ O →
    ∃ V ∈ T, x ∈ V ∧ ∀ a ∈ V, ∀ b, InvAt I a b → b ∈ O

variable (l : Linked H m) (s : Base G d) (r : ReadsOpen G D) (f : Refines H s)
include l f r

theorem hausdorff : HausdorffSet (car H D) (opens H D) := by
  let _ := s.basis.topology
  let _ := s.separated
  intro x hx y hy ne
  obtain ⟨i,e⟩ := (reps l d x).mp hx
  obtain ⟨j,g⟩ := (reps l d y).mp hy
  have h : i ≠ j := by rintro rfl; exact ne (e.trans g.symm)
  obtain ⟨V,W,hv,hw,p⟩ := t2_separation_nhds h
  obtain ⟨A,a,k,t⟩ := f i V hv
  obtain ⟨B,b,u,v⟩ := f j W hw
  refine ⟨_,a,_,b,(PSet.Mem.congr_left e).mpr k,(PSet.Mem.congr_left g).mpr u,?_⟩
  intro z hz hz'
  obtain ⟨w,q,c⟩ := open_point l s r a hz
  exact Set.disjoint_left.mp p (t c) (v ((PSet.Mem.congr_left q).mp hz'))

theorem inverse_continuous : ContinuousInverse (car H D) (opens H D) (read H (inverseName D)) := by
  let _ := s.basis.topology
  let _ := s.basis.isTopologicalGroup
  intro x hx y a O ho hy
  obtain ⟨i,e⟩ := (reps l d x).mp hx
  have h := ((topology_iff l s r _).mp ho).2.2
  have v : i⁻¹ ∈ pull H G d O := (PSet.Mem.congr_left ((inv_at l e y).mp a)).mp hy
  obtain ⟨V,u,t,w⟩ := f i _ (continuous_inv.continuousAt.preimage_mem_nhds (h.mem_nhds v))
  refine ⟨_,u,(PSet.Mem.congr_left e).mpr t,?_⟩
  intro z hz p hp
  obtain ⟨j,g,q⟩ := open_point l s r u hz
  exact (PSet.Mem.congr_left ((inv_at l g p).mp hp)).mpr (w q)

theorem product_continuous (n : Names M D) :
    ContinuousProduct (car H D) (opens H D) (read H (multGraph D)) := by
  let _ := s.basis.topology
  let _ := s.basis.isTopologicalGroup
  intro x hx y hy z a O ho hz
  obtain ⟨i,e⟩ := (reps l d x).mp hx
  obtain ⟨j,g⟩ := (reps l d y).mp hy
  have h := ((topology_iff l s r _).mp ho).2.2
  have v : i*j ∈ pull H G d O := (PSet.Mem.congr_left ((mul_at l n e g z).mp a)).mp hz
  have k : (fun p : Points G d × Points G d => p.1*p.2) ⁻¹' pull H G d O ∈ 𝓝 (i,j) :=
    continuous_mul.continuousAt.preimage_mem_nhds (h.mem_nhds v)
  rw [nhds_prod_eq,Filter.mem_prod_iff] at k
  obtain ⟨V,u,W,t,c⟩ := k
  obtain ⟨A,ha,mx,b⟩ := f i V u
  obtain ⟨B,hb,my,d'⟩ := f j W t
  refine ⟨_,ha,_,hb,(PSet.Mem.congr_left e).mpr mx,(PSet.Mem.congr_left g).mpr my,?_⟩
  intro p hp q hq z' hz'
  obtain ⟨w,s₁,e₁⟩ := open_point l s r ha hp
  obtain ⟨w',s₂,e₂⟩ := open_point l s r hb hq
  exact (PSet.Mem.congr_left ((mul_at l n s₁ s₂ _).mp hz')).mpr
    (c (a := (w,w')) ⟨b e₁,d' e₂⟩)

end IU1796.OrdinaryGroups
