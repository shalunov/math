import FewSlices1794

/-! Omit a branch of the actual ground power space, with no regularity assumption at Q. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {A : Obj.{u}}

theorem SingularData.times_k (s : SingularData V K M) (q : GroundPower V K Q)
    (d : Ground V) (ha : a ∈ V) (h : Short V Q a) (ht : T ∈ V)
    (pr : Cartesian a K T) : Short V Q T := by
  obtain ⟨_,hi,u⟩ := h
  have iv := d.trans q.ground hi
  have hk := s.ground
  obtain ⟨_,hb,v⟩ := d.product iv hk
  obtain ⟨_,hy,ne⟩ := s.two
  have m : Short V Q _ := d.short_times hk s.initial (s.square d) s.short hy ne
    q.ground q.ordinal q.above hi hk (d.self_le hk) hb v
  exact m.down d q.ground ht hb (d.cart_le ha hk iv hk ht hb pr v u (d.self_le hk))

theorem Ground.omit_slice (d : Ground V) (s : SingularData V K M) (q : GroundPower V K Q)
    (ha : A ∈ V) (bij : SetBijection V Q A)
    (ht : T ∈ V) (h : Short V Q T) (hf : F ∈ V)
    (rows : ∀ t ∈ T, ∃ Y ∈ V, SliceOf A F t Y ∧ Short V K Y) :
    ∃ y ∈ A, ∀ t ∈ T, pairSet t y ∉ F := by
  obtain ⟨E,he,fn,sur,inj⟩ := bij
  have aq : SetAtMost V A Q := ⟨_,he,fun _ hx => (fn.2 _ hx).2,sur⟩
  obtain ⟨_,hl,lin⟩ := d.arrange ha q.ground q.ordinal aq
  obtain ⟨_,hb,cart⟩ := d.product ht s.ground
  by_contra miss
  have all : ∀ y ∈ A, ∃ t ∈ T, pairSet t y ∈ F := by
    intro y hy
    by_contra n
    exact miss ⟨_,hy,fun _ ht p => n ⟨_,ht,p⟩⟩
  have le := d.count_slices s ha hl lin ht hf hb cart rows all
  have qa : SetAtMost V Q A := by
    apply d.map_bound ha q.ground (fun x y => pairSet y x ∈ E)
    · unfold Binary; ground_formula
    · exact fun _ _ _ _ ex ey => (PSet.Mem.congr_left (pairSet_congr ey ex)).mp
    · exact inj
    · exact fun _ hx => (fn.2 _ hx).1
  exact (s.times_k q d ht h hb cart).not_cover d q.ground q.initial hb
    (d.compose q.ground ha hb qa le)

end IU1794.Extension.Internal.Ordinary.Total
end
