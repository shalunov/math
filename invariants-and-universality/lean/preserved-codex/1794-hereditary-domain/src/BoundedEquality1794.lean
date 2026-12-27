import GroundClosure1794

/-! A single ground set of comparisons for all subnames in a transitive
bound. Build its greatest back-and-forth relation by bounded separation.
The proof does not require a satisfaction or truth theorem. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {T S : Obj.{u}}

def tag3 (x y p : Obj.{u}) := pairSet (pairSet x y) p

def Rel (S x y p : Obj.{u}) := tag3 x y p ∈ S ∨ tag3 y x p ∈ S

def Match (T C R S a b p : Obj.{u}) :=
  ∀ x ∈ T, ∀ v ∈ C, pairSet x v ∈ a →
    ∀ q ∈ C, pairSet q p ∈ R → pairSet q v ∈ R →
    ∃ y ∈ T, ∃ w ∈ C, pairSet y w ∈ b ∧
      ∃ r ∈ C, pairSet r q ∈ R ∧ pairSet r w ∈ R ∧ Rel S x y r

def Good (T C R S : Obj.{u}) :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ p ∈ C, Rel S a b p → Match T C R S a b p

theorem Rel.flip {p : Obj.{u}} (h : Rel S x y p) : Rel S y x p := h.symm

theorem Rel.move {x' y' p p' : Obj.{u}} (h : Rel S x y p)
    (ex : x.Equiv x') (ey : y.Equiv y') (ep : p.Equiv p') : Rel S x' y' p' := by
  rcases h with h|h
  · exact .inl ((PSet.Mem.congr_left (pairSet_congr (pairSet_congr ex ey) ep)).mp h)
  · exact .inr ((PSet.Mem.congr_left (pairSet_congr (pairSet_congr ey ex) ep)).mp h)

theorem Match.move {a' b' p p' : Obj.{u}} (h : Match T C R S a b p)
    (ea : a.Equiv a') (eb : b.Equiv b') (ep : p.Equiv p') : Match T C R S a' b' p' := by
  intro x hx v hv he q hq hl hu
  obtain ⟨y,hy,w,hw,hm,s⟩ := h _ hx _ hv ((PSet.Mem.congr_right ea).mpr he) _ hq
    ((PSet.Mem.congr_left (pairSet_congr (.refl _) ep)).mpr hl) hu
  exact ⟨_,hy,_,hw,(PSet.Mem.congr_right eb).mp hm,s⟩

theorem Match.extend {D p : Obj.{u}} (h : Match T C R S a b p)
    (sub : ∀ x ∈ T, ∀ y ∈ T, ∀ r ∈ C, Rel S x y r → Rel D x y r) :
    Match T C R D a b p := by
  intro x hx v hv he q hq hl hu
  obtain ⟨y,hy,w,hw,hm,r,hr,hrq,hrw,hxy⟩ := h _ hx _ hv he _ hq hl hu
  exact ⟨_,hy,_,hw,hm,_,hr,hrq,hrw,sub _ hx _ hy _ hr hxy⟩

structure Fixed (T C R S : Obj.{u}) : Prop where
  good : Good T C R S
  close : ∀ a ∈ T, ∀ b ∈ T, ∀ p ∈ C, Match T C R S a b p →
    Match T C R S b a p → Rel S a b p

set_option maxHeartbeats 2400000 in
theorem fixed (d : Ground V) (ht : T ∈ V) (hc : C ∈ V) (hr : R ∈ V) :
    ∃ S ∈ V, Fixed T C R S := by
  obtain ⟨D,hd,dd⟩ := d.product ht ht
  obtain ⟨A,ha,da⟩ := d.product hd hc
  obtain ⟨L,hl,dl⟩ := d.power ha
  have box (x) (hx : x ∈ T) (y) (hy : y ∈ T) (p) (hp : p ∈ C) : tag3 x y p ∈ A :=
    (da _).mpr ⟨_,(dd _).mpr ⟨_,hx,_,hy,.refl _⟩,_,hp,.refl _⟩
  have fm : Formula V (fun z => ∃ W ∈ L, z ∈ W ∧ Good T C R W) := by
    unfold Good Match Rel tag3
    ground_formula
  obtain ⟨S,hs,ds⟩ := d.sep ha _ fm
  have sub : S ⊆ A := PSet.subset_iff.mpr fun z hz => ((ds _).mp hz).1
  have maximal (W) (hw : W ∈ V) (sw : W ⊆ A) (gw : Good T C R W) (z) (hz : z ∈ W) :
      z ∈ S := (ds _).mpr ⟨PSet.subset_iff.mp sw hz,_,(dl W hw).mpr sw,hz,gw⟩
  have good : Good T C R S := by
    intro x hx y hy p hp he
    have find : ∃ W ∈ L, Rel W x y p ∧ Good T C R W := by
      rcases he with h|h
      · obtain ⟨W,hw,hm,hg⟩ := ((ds _).mp h).2
        exact ⟨W,hw,.inl hm,hg⟩
      · obtain ⟨W,hw,hm,hg⟩ := ((ds _).mp h).2
        exact ⟨W,hw,.inr hm,hg⟩
    obtain ⟨W,hw,hm,hg⟩ := find
    have liftW := maximal W (d.trans hl hw) ((dl _ (d.trans hl hw)).mp hw) hg
    exact (hg _ hx _ hy _ hp hm).extend fun _ _ _ _ _ _ h =>
      Or.imp (liftW _) (liftW _) h
  refine ⟨S,hs,good,?_⟩
  intro x hx y hy p hp hxy hyx
  obtain ⟨W,hw,dw⟩ := d.adjoin hs (d.trans ha (box _ hx _ hy _ hp))
  have inc : ∀ z ∈ S, z ∈ W := fun z hz => (dw z).mpr (.inl hz)
  have subW : W ⊆ A := by
    apply PSet.subset_iff.mpr
    intro z hz
    rcases (dw _).mp hz with h|h
    · exact PSet.subset_iff.mp sub h
    · exact (PSet.Mem.congr_left h).mpr (box _ hx _ hy _ hp)
  refine .inl (maximal W hw subW ?_ _ ((dw _).mpr (.inr (.refl _))))
  intro a ha' b hb' q hq he
  refine Match.extend (S := S) ?_ fun _ _ _ _ _ _ h => Or.imp (inc _) (inc _) h
  rcases he with he|he
  · rcases (dw _).mp he with he|he
    · exact good _ ha' _ hb' _ hq (.inl he)
    obtain ⟨e,ep⟩ := groundPair_inj he
    obtain ⟨ea,eb⟩ := groundPair_inj e
    exact hxy.move ea.symm eb.symm ep.symm
  · rcases (dw _).mp he with he|he
    · exact good _ ha' _ hb' _ hq (.inr he)
    obtain ⟨e,ep⟩ := groundPair_inj he
    obtain ⟨eb,ea⟩ := groundPair_inj e
    exact hyx.move ea.symm eb.symm ep.symm

end IU1794.Extension.Internal.Ordinary.Total
end
