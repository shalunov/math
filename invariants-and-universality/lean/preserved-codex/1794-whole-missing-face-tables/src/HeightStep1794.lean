import ProjectionStep1794

/-! Compute the next weight by choosing the least ordinal above the new coordinate value and at least the previous weight. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {A : Obj.{u}}

theorem Ground.cofinality_limit (d : Ground V) (s : SingularData V K M)
    (cf : ∀ y ∈ M, ¬Cofinal V y K) (hy : y ∈ M) : ∃ z ∈ M, y ∈ z := by
  obtain ⟨_,hg,fn,u⟩ := s.sequence
  obtain ⟨_,hi,m⟩ := d.stage_bounded s cf hg ⟨fn,u⟩ hy
  obtain ⟨_,hj,v⟩ := (fn.2 _ hy).1
  obtain ⟨a,ha,l,r⟩ := s.ordinal.max hi hj
  obtain ⟨z,hz,_,hb,e,b⟩ := u _ ha
  rcases (s.ordinal.element s.short).linear _ hy _ hz with h|h|h
  · exact ⟨_,hz,h⟩
  · have eb := (fn.2 _ hz).2 _ hb _ hj e
      ((PSet.Mem.congr_left (pairSet_congr h (.refl _))).mp v)
    exact (PSet.mem_wf.irrefl.irrefl a (PSet.subset_iff.mp r
      ((PSet.Mem.congr_right eb).mp b))).elim
  exact (PSet.mem_wf.irrefl.irrefl a (PSet.subset_iff.mp l (m _ ⟨_,h,_,hb,e,b⟩))).elim

theorem SingularData.nonempty (s : SingularData V K M) : ∃ i, i ∈ M := by
  obtain ⟨_,_,_,m⟩ := s.sequence
  obtain ⟨_,hi,_⟩ := m _ s.short
  exact ⟨_,hi⟩

def NextBound (A Y M W p z : Obj.{u}) :=
  ∃ x ∈ A, ∃ y ∈ Y, p.Equiv (pairSet x y) ∧
    ∃ u ∈ M, ∃ v ∈ M, pairSet x u ∈ W ∧ pairSet x v ∈ y ∧ Weak u z ∧ v ∈ z

theorem Ground.next_height (d : Ground V) (s : SingularData V K M)
    (cf : ∀ y ∈ M, ¬Cofinal V y K) (ha : A ∈ V) (hy : Y ∈ V) (fn : FullFunctions V A M Y)
    (hw : W ∈ V) (w : SetFunction A M W) (ht : T ∈ V) (pr : Cartesian A Y T) :
    ∃ H ∈ V, SetFunction T M H ∧
      ∀ x ∈ A, ∀ y ∈ Y, ∀ u ∈ M, ∀ v ∈ M, pairSet x u ∈ W → pairSet x v ∈ y →
        ∃ z ∈ M, pairSet (pairSet x y) z ∈ H ∧ Weak u z ∧ v ∈ z := by
  have om := s.ordinal.element s.short
  have hm := d.trans s.ground s.short
  have fm : Binary V (NextBound A Y M W) := by unfold Binary NextBound Weak;ground_formula
  have ex : Compatible (NextBound A Y M W) := by
    rintro _ _ _ _ ep ez ⟨_,hx,_,hy,e,_,hu,_,hv,u,v,a,b⟩
    exact ⟨_,hx,_,hy,ep.symm.trans e,_,hu,_,hv,u,v,a.move (.refl _) ez,
      (PSet.Mem.congr_right ez).mp b⟩
  obtain ⟨F,hf,_,r⟩ := d.relation ht hm _ fm ex
  have all (p) (h : p ∈ T) : ∃ z ∈ M, pairSet p z ∈ F := by
    obtain ⟨_,hx,_,hY,e⟩ := (pr _).mp h
    obtain ⟨_,hu,a⟩ := (w.2 _ hx).1
    obtain ⟨_,hv,b⟩ := (((fn _ (d.trans hy hY)).mp hY).2 _ hx).1
    obtain ⟨u,hz,vz⟩ := d.cofinality_limit s cf hv
    rcases om.linear _ hu _ hz with t|t|t
    · exact ⟨_,hz,(r _ h _ hz).mpr ⟨_,hx,_,hY,e,_,hu,_,hv,a,b,.inl t,vz⟩⟩
    · exact ⟨_,hz,(r _ h _ hz).mpr ⟨_,hx,_,hY,e,_,hu,_,hv,a,b,.inr t,vz⟩⟩
    · exact ⟨_,hu,(r _ h _ hu).mpr ⟨_,hx,_,hY,e,_,hu,_,hv,a,b,.inr (.refl _),
        (om.element hu).trans t vz⟩⟩
  obtain ⟨H,hh,f,m⟩ := d.first_values ht hm om hf all
  refine ⟨_,hh,f,fun x hx y hY u hu v hv a b => ?_⟩
  have pt := (pr _).mpr ⟨_,hx,_,hY,.refl _⟩
  obtain ⟨z,hz,e⟩ := (f.2 _ pt).1
  obtain ⟨_,_,_,_,e',_,hu',_,hv',a',b',l,t⟩ := (r _ pt _ hz).mp (m _ e)
  obtain ⟨ex,ey⟩ := groundPair_inj e'
  have eu := (w.2 _ hx).2 _ hu' _ hu
    ((PSet.Mem.congr_left (pairSet_congr ex (.refl _))).mpr a') a
  have ev := (((fn _ (d.trans hy hY)).mp hY).2 _ hx).2 _ hv' _ hv
    ((PSet.Mem.congr_right ey).mpr ((PSet.Mem.congr_left (pairSet_congr ex (.refl _))).mpr b')) b
  exact ⟨_,hz,e,l.move eu (.refl _),(PSet.Mem.congr_left ev).mp t⟩

end IU1794.Extension.Internal.Ordinary.Total
end
