import OmittedBranch1794

/-! Each branch read as a union of initial segments from a small set of colors is determined by a subset of that set. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {A L G U : Obj.{u}}

def UnionCode (K Z G a S x : Obj.{u}) :=
  ∀ y ∈ K, y ∈ x ↔ ∃ w ∈ Z, ∃ b ∈ S, pairSet w b ∈ G ∧ pairSet a y ∈ w

theorem UnionCode.unique (h : UnionCode K Z G a S x) (t : UnionCode K Z G a S y)
    (hx : x ⊆ K) (hy : y ⊆ K) : x.Equiv y :=
  PSet.Mem.ext fun _ =>
    ⟨fun p => (t _ (PSet.subset_iff.mp hx p)).mpr ((h _ (PSet.subset_iff.mp hx p)).mp p),
     fun p => (h _ (PSet.subset_iff.mp hy p)).mpr ((t _ (PSet.subset_iff.mp hy p)).mp p)⟩

def Captured (C L A J K Z G a U t z x : Obj.{u}) :=
  ∃ j ∈ J, ∃ i ∈ K, z.Equiv (pairSet j i) ∧
    ∃ S ∈ U, (∀ y ∈ S, BoxImage C L A j i t y) ∧ UnionCode K Z G a S x

set_option maxHeartbeats 1800000 in
theorem Ground.capture_graph (d : Ground V) (hc : C ∈ V) (hl : L ∈ V)
    (hA : A ∈ V) (hj : J ∈ V) (hk : K ∈ V) (hz : Z ∈ V)
    (hg : G ∈ V) (ha : a ∈ V) (hu : U ∈ V) (ht : t ∈ V) (hb : b ∈ V) :
    ∃ F ∈ V, ∀ z ∈ b, ∀ x ∈ U, pairSet z x ∈ F ↔ Captured C L A J K Z G a U t z x := by
  have fm : Binary V (Captured C L A J K Z G a U t) := by
    unfold Binary Captured BoxImage Box tag3 UnionCode
    simp only [iff_iff_implies_and_implies]
    ground_formula
  have ext : Compatible (Captured C L A J K Z G a U t) := by
    rintro z x u y ez ex ⟨_,hi,_,hj,m,_,hs,w,r⟩
    exact ⟨_,hi,_,hj,ez.symm.trans m,_,hs,w,by
      simpa only [UnionCode,PSet.Mem.congr_right ex] using r⟩
  obtain ⟨_,hf,_,m⟩ := d.relation hb hu _ fm ext
  exact ⟨_,hf,m⟩

theorem Ground.capture_small (d : Ground V) (s : SingularData V K M)
    (hz : Z ∈ V) (hg : G ∈ V) (ha : a ∈ V) (hu : U ∈ V) (power : FullSubsets V K U)
    (hf : F ∈ V) (jv : J ∈ V) (hj : j ∈ J) (hi : i ∈ K) (e' : z.Equiv (pairSet j i))
    (r : ∀ x ∈ U, pairSet z x ∈ F ↔ Captured C L A J K Z G a U t z x)
    (hw : W ∈ V) (small : Short V K W)
    (m : ∀ y, y ∈ W ↔ y ∈ K ∧ BoxImage C L A j i t y) :
    ∃ Y ∈ V, SliceOf U F z Y ∧ Short V K Y := by
  have hk := s.ground
  have zv := d.ordered (d.trans jv hj) (d.trans hk hi)
  have zv' := (PSet.Mem.congr_left e').mpr zv
  have fm : Formula V (fun x => pairSet z x ∈ F) := by ground_formula
  obtain ⟨Y,hy,v⟩ := d.sep hu _ fm
  obtain ⟨_,hb,b⟩ := d.power hw
  have u (x) (h : x ∈ Y) := ((v x).mp h).1
  have sub (x) (h : x ∈ Y) := (power x (d.trans hu (u _ h))).mp (u _ h)
  refine ⟨_,hy,⟨u,fun _ h => (v _).trans (and_iff_right h)⟩,
    (s.powers d hw small hb b).down d hk hy hb ?_⟩
  apply d.map_bound hb hy (UnionCode K Z G a)
  · unfold Binary UnionCode
    simp only [iff_iff_implies_and_implies]
    ground_formula
  · intro x y z w ex ey h
    simpa only [UnionCode,PSet.Mem.congr_right ex,PSet.Mem.congr_right ey] using h
  · exact fun _ _ _ h _ h' l n => l.unique n (sub _ h) (sub _ h')
  · intro x hx
    obtain ⟨_,_,_,_,eq,S,hs,f,n⟩ := (r _ (u _ hx)).mp ((v _).mp hx).2
    obtain ⟨ej,ei⟩ := groundPair_inj (eq.symm.trans e')
    have sv := d.trans hu hs
    refine ⟨_,(b _ sv).mpr ?_,n⟩
    apply PSet.subset_iff.mpr
    intro y hy
    refine (m _).mpr ⟨PSet.subset_iff.mp ((power _ sv).mp hs) hy,?_⟩
    simpa only [BoxImage,Box,tag3,PSet.Mem.congr_right ei,PSet.Mem.congr_left
      (pairSet_congr (pairSet_congr (pairSet_congr ej (.refl _)) (.refl _)) (.refl _))] using f _ hy

end IU1794.Extension.Internal.Ordinary.Total
end
