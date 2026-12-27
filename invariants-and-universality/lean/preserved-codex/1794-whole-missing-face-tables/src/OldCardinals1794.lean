import BooleanInstances1794

/-! The ordinary well-ordering principle for ground sets suffices to supply the cardinal of the old power set. Strict increase is proved by a ground diagonal. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

def WellOrderable (V : Obj.{u}) :=
  ∀ a ∈ V, ∃ b ∈ V, OrdinalDomain b ∧ SetInitial V b ∧ SetBijection V b a

theorem Ground.cantor (d : Ground V) (ha : a ∈ V) (hs : S ∈ V)
    (p : FullSubsets V a S) : ¬SetAtMost V S a := by
  rintro ⟨F,hf,one,sur⟩
  have fm : Formula V (fun x => ¬∃ y ∈ S, pairSet x y ∈ F ∧ x ∈ y) := by ground_formula
  obtain ⟨Y,hy,r⟩ := d.sep ha _ fm
  have mem := (p _ hy).mpr (PSet.subset_iff.mpr fun _ h => ((r _).mp h).1)
  obtain ⟨x,hx,e⟩ := sur _ mem
  have n : x ∉ Y := fun h => ((r _).mp h).2 ⟨_,mem,e,h⟩
  refine n ((r x).mpr ⟨hx,?_⟩)
  rintro ⟨_,ht,t,h⟩
  exact n ((PSet.Mem.congr_right (one _ hx _ ht _ mem t e)).mp h)

theorem Ground.strict_power (d : Ground V) (ha : a ∈ V) (oa : OrdinalDomain a)
    (hb : b ∈ V) (ob : OrdinalDomain b) (h : IsPowerOrdinal V a b) : a ∈ b := by
  obtain ⟨_,_,hs,r,_,hf,u,sur,_⟩ := h
  apply (ob.sub_or_mem oa).resolve_left
  intro sub
  exact d.cantor ha hs r (d.compose hs hb ha ⟨_,hf,fun _ hx => (u.2 _ hx).2,sur⟩
    (d.inclusion hb ha sub))

theorem Ground.power_code (d : Ground V) (w : WellOrderable V)
    (hk : K ∈ V) (o : OrdinalDomain K) : ∃ Q, GroundPower V K Q := by
  obtain ⟨_,hs,p⟩ := d.power hk
  obtain ⟨_,hq,oq,i,b⟩ := w _ hs
  exact ⟨_,hq,oq,d.strict_power hk o hq oq ⟨i,_,hs,p,b⟩,i,_,hs,p,b⟩

end IU1794.Extension.Internal.Ordinary.Total
end
