import AxisBound1794

/-! The one-axis start has identity height and precisely one empty face. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {Θ : Obj.{u}}

def FirstAxis (M : Obj.{u}) (_ : PUnit.{u+2}) := Point M M

def firstCodes (M : Obj.{u}) : Coordinates (FirstAxis M) where
  nodes := M
  ports := {M}
  site x := repr (C := M) (R := M) (x PUnit.unit)
  face _ := M
  node := by
    constructor
    · intro y
      constructor
      · intro h
        obtain ⟨p,e'⟩ := repr_all M h
        exact ⟨fun _ => p,e'⟩
      · rintro ⟨x,e'⟩
        exact (PSet.Mem.congr_left e').mpr (repr_mem _)
    · intro x y e'
      funext i
      cases i
      exact repr_inj e'
  port := by
    constructor
    · intro z
      rw [PSet.mem_singleton]
      exact ⟨fun h => ⟨⟨PUnit.unit,fun j => (j.property (Subsingleton.elim _ _)).elim⟩,h⟩,
        fun ⟨_,h⟩ => h⟩
    · rintro ⟨⟨⟩,x⟩ ⟨⟨⟩,y⟩ _
      apply congrArg (Sigma.mk PUnit.unit)
      funext j
      exact (j.property (Subsingleton.elim _ _)).elim

theorem Ground.first_axis (d : Ground V) (s : SingularData V K M)
    (cf : ∀ y ∈ M, ¬Cofinal V y K) (ho : omegaCode ∈ K)
    (b : BethOmega V M Θ) : Weighted V M Θ (firstCodes M) := by
  have hm := d.trans s.ground s.short
  have hv := d.trans s.ground ho
  obtain ⟨_,hi⟩ := s.nonempty
  obtain ⟨p,_⟩ := repr_all M hi
  obtain ⟨ht,ot,mt,_⟩ := b.properties d
  have m : Short V Θ M := ⟨_,mt,d.self_le hm⟩
  refine ⟨hm,d.single hm,?_,⟨fun _ => p⟩,m,fun _ => ⟨_,hm,_,repr_enum M,
    m.to_le d ht ot hm⟩,?_⟩
  · refine d.edge_union (l₀ := firstCodes M) hm fun i =>
      d.one_section (d.positions hv) hm (d.single hm) i (fun _ y => y.Equiv M) ?_ ?_ ?_
    · unfold Binary;ground_formula
    · exact fun _ _ _ => Iff.rfl
    · exact fun _ _ _ _ _ e' h => e'.symm.trans h
  · have fm : Binary V PSet.Equiv := by unfold Binary;ground_formula
    obtain ⟨W,hw,r,w⟩ := d.relation hm hm _ fm (fun _ _ _ _ a b h =>
      a.symm.trans (h.trans b))
    refine ⟨_,hw,⟨r,fun x hx => ⟨⟨_,hx,(w _ hx _ hx).mpr (.refl _)⟩,?_⟩⟩,?_⟩
    · exact fun _ hy _ hz a b => ((w _ hx _ hy).mp a).symm.trans ((w _ hx _ hz).mp b)
    · intro F _ f
      obtain ⟨_,hy,t⟩ := (f.2 M (PSet.mem_singleton.mpr (.refl M))).1
      obtain ⟨_,hz,v⟩ := d.cofinality_limit s cf hy
      obtain ⟨q,eq⟩ := repr_all M hz
      exact ⟨fun _ => q,_,hz,(w _ (repr_mem q) _ hz).mpr eq.symm,fun _ => ⟨_,v,t⟩⟩

end IU1794.Extension.Internal.Ordinary.Total
end
