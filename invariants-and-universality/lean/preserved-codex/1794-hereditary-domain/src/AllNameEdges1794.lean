import IUOrdinarySets1794

/-! Unrestricted hereditary names. The only parameters of the valuation
are the original condition set and the given set filter. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
abbrev Obj := SetObj.{u}
variable {V C R g a b x y z : Obj.{u}}

def Trans (V : Obj.{u}) := ∀ ⦃a⦄, a ∈ V → ∀ ⦃x⦄, x ∈ a → x ∈ V

theorem pair_down (t : Trans V) (ha : a ∈ V) (h : pairSet x y ∈ a) : x ∈ V := by
  have he : ({x} : Obj.{u}) ∈ pairSet x y := PSet.mem_pair.mpr (.inl (.refl _))
  exact t (t (t ha h) he) (PSet.mem_singleton.mpr (.refl _))

theorem pair_lt (h : pairSet x y ∈ a) :
    Relation.TransGen (fun i j : Obj.{u} => i ∈ j) x a := by
  have he : ({x} : Obj.{u}) ∈ pairSet x y := PSet.mem_pair.mpr (.inl (.refl _))
  exact .tail (.tail (.single (PSet.mem_singleton.mpr (.refl _))) he) h

theorem name_congr (h : x.Equiv y) (hx : IsName C x) : IsName C y := by
  obtain ⟨S,⟨b,hb,eb⟩,hs⟩ := hx
  exact ⟨S,⟨_,hb,h.symm.trans eb⟩,hs⟩

theorem children (ha : IsName C a) {w} (hw : w ∈ a) :
    ∃ t, IsName C t ∧ ∃ p ∈ C, w.Equiv (pairSet t p) := by
  obtain ⟨S,⟨b,hb,eb⟩,hs⟩ := ha
  obtain ⟨t,ht,p,hp,e⟩ := hs _ hb w ((PSet.Mem.congr_right eb).mp hw)
  exact ⟨t,⟨S,⟨t,ht,.refl _⟩,hs⟩,p,hp,e⟩

theorem child (ha : IsName C a) (h : pairSet x y ∈ a) : IsName C x := by
  obtain ⟨t,ht,_,_,e⟩ := children ha h
  exact name_congr (groundPair_inj e).1.symm ht

theorem intro_name (h : ∀ z ∈ a, ∃ t, IsName C t ∧ ∃ p ∈ C, z.Equiv (pairSet t p)) :
    IsName C a := by
  let S := {x : Obj.{u} | x = a ∨ IsName C x}
  refine ⟨S,⟨a,.inl rfl,.refl _⟩,?_⟩
  intro b hb z hz
  have aux : ∃ t, IsName C t ∧ ∃ p ∈ C, z.Equiv (pairSet t p) := by
    rcases hb with he|hn
    · exact h z (he ▸ hz)
    · exact children hn hz
  obtain ⟨t,ht,e⟩ := aux
  exact ⟨t,.inr ht,e⟩

theorem eval_congr (C g : Obj.{u}) (h : a.Equiv b) :
    (evalAt C g a).Equiv (evalAt C g b) := by
  induction a using PSet.mem_wf.transGen.induction generalizing b with
  | h a ih =>
    apply PSet.Mem.ext
    intro z
    rw [evalAt_mem,evalAt_mem]
    constructor
    · rintro ⟨s,hs,ez⟩
      obtain ⟨t,ht,et⟩ := Slots.select ((PSet.Mem.congr_right h).mp s.entry)
      exact ⟨t,by rw [ht]; exact hs,ez.trans (ih s.child s.lt et)⟩
    · rintro ⟨s,hs,ez⟩
      obtain ⟨t,ht,et⟩ := Slots.select ((PSet.Mem.congr_right h).mpr s.entry)
      exact ⟨t,by rw [ht]; exact hs,ez.trans (ih t.child t.lt et.symm).symm⟩

theorem eval_edge (C g a z : Obj.{u}) :
    z ∈ evalAt C g a ↔ ∃ t, ∃ p ∈ C, p ∈ g ∧ pairSet t p ∈ a ∧ z.Equiv (evalAt C g t) := by
  rw [evalAt_mem]
  constructor
  · rintro ⟨s,hs,e⟩
    exact ⟨_,_,PSet.mem_def.mpr ⟨s.cond,.refl _⟩,hs,s.entry,e⟩
  · rintro ⟨t,p,hp,hg,ha,e⟩
    obtain ⟨i,ei⟩ := PSet.mem_def.mp hp
    have hx := (PSet.Mem.congr_left (pairSet_congr (.refl t) ei)).mp ha
    obtain ⟨s,hs,es⟩ := Slots.select (k := C.Func) (p := i) hx
    exact ⟨s,by rw [hs]; exact (PSet.Mem.congr_left ei).mp hg,e.trans (eval_congr C g es)⟩

theorem in_extension :
    z ∈ byNames V C g ↔ ∃ a ∈ V, IsName C a ∧ z.Equiv (evalAt C g a) := by
  rw [byNames,PSet.mem_def]
  constructor
  · rintro ⟨i,e⟩
    exact ⟨_,PSet.mem_def.mpr ⟨i.val,.refl _⟩,i.property,e⟩
  · rintro ⟨a,ha,h,e⟩
    obtain ⟨i,ei⟩ := PSet.mem_def.mp ha
    exact ⟨⟨i,name_congr ei h⟩,e.trans (eval_congr C g ei)⟩

theorem trans_extension (t : Trans V) : Trans (byNames V C g) := by
  intro x hx y hy
  obtain ⟨a,ha,h,ex⟩ := in_extension.mp hx
  obtain ⟨b,p,_,_,he,ey⟩ := (eval_edge _ _ _ _).mp ((PSet.Mem.congr_right ex).mp hy)
  exact in_extension.mpr ⟨b,pair_down t ha he,child h he,ey⟩

end IU1794.Extension.Internal.Ordinary.Total
end
