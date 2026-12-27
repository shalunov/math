import HighSlice1794

/-! A branch is coded by its intersections with successive unions along an old cofinal sequence. The sequence need not be monotone. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {A U G : Obj.{u}}

def Starts (K M G : Obj.{u}) :=
  SetFunction M K G ∧ ∀ x ∈ K, ∃ j ∈ M, ∃ i ∈ K, pairSet j i ∈ G ∧ x ∈ i

def BelowStage (K G y x : Obj.{u}) :=
  ∃ j ∈ y, ∃ i ∈ K, pairSet j i ∈ G ∧ x ∈ i

def Stamp (K G a b y z : Obj.{u}) :=
  (∀ t ∈ z, ∃ x ∈ K, t.Equiv (pairSet a x)) ∧
  ∀ x ∈ K, pairSet a x ∈ z ↔ x ∈ b ∧ BelowStage K G y x

theorem Stamp.unique (h : Stamp K G a b y z) (w : Stamp K G a b y s) :
    z.Equiv s := by
  apply PSet.Mem.ext
  intro t
  constructor
  · intro m
    obtain ⟨_,hx,e⟩ := h.1 _ m
    exact (PSet.Mem.congr_left e).mpr ((w.2 _ hx).mpr
      ((h.2 _ hx).mp ((PSet.Mem.congr_left e).mp m)))
  · intro m
    obtain ⟨_,hx,e⟩ := w.1 _ m
    exact (PSet.Mem.congr_left e).mpr ((h.2 _ hx).mpr
      ((w.2 _ hx).mp ((PSet.Mem.congr_left e).mp m)))

theorem Ground.stage_bounded (d : Ground V) (s : SingularData V K M)
    (cf : ∀ y ∈ M, ¬Cofinal V y K) (hg : G ∈ V) (h : Starts K M G) (hy : y ∈ M) :
    ∃ i ∈ K, ∀ x, BelowStage K G y x → x ∈ i := by
  have hk := s.ground
  have om := s.ordinal.element s.short
  have yv := d.trans (d.trans hk s.short) hy
  have fm : Binary V (fun j i => pairSet j i ∈ G) := by unfold Binary; ground_formula
  obtain ⟨F,hf,p,r⟩ := d.relation yv hk _ fm (fun _ _ _ _ a b =>
    (PSet.Mem.congr_left (pairSet_congr a b)).mp)
  have fn : SetFunction y K F := by
    refine ⟨p,fun j hj => ⟨?_,?_⟩⟩
    · obtain ⟨_,hi,e'⟩ := (h.1.2 _ (om.trans hy hj)).1
      exact ⟨_,hi,(r _ hj _ hi).mpr e'⟩
    · exact fun _ hi _ hu a b => (h.1.2 _ (om.trans hy hj)).2 _ hi _ hu
        ((r _ hj _ hi).mp a) ((r _ hj _ hu).mp b)
  obtain ⟨_,hi,t⟩ := s.bounded (cf _ hy) hf fn
  refine ⟨_,hi,?_⟩
  rintro x ⟨_,hj,_,hu,e',a⟩
  obtain ⟨_,_,_,m,v⟩ := t _ ((r _ hj _ hu).mpr e')
  exact (s.ordinal.element hi).trans ((PSet.Mem.congr_left (groundPair_inj v).2).mpr m) a

theorem Ground.stamp (d : Ground V) (s : SingularData V K M)
    (cf : ∀ y ∈ M, ¬Cofinal V y K) (hg : G ∈ V) (h : Starts K M G)
    (hu : U ∈ K) (ha : a ∈ U) (ht : T ∈ V) (pr : Cartesian U K T)
    (hb : b ∈ V) (hy : y ∈ M) :
    ∃ z ∈ V, z ⊆ T ∧ (∃ i ∈ K, Box U i z) ∧ Stamp K G a b y z := by
  have hk := s.ground
  have av := d.trans (d.trans hk hu) ha
  have yv := d.trans (d.trans hk s.short) hy
  obtain ⟨i,hi,cut⟩ := d.stage_bounded s cf hg h hy
  have fm : Formula V (fun t : Obj.{u} => ∃ x ∈ K,
      t.Equiv (pairSet a x) ∧ x ∈ b ∧ BelowStage K G y x) := by
    unfold BelowStage; ground_formula
  obtain ⟨z,hz,r⟩ := d.sep ht _ fm
  refine ⟨_,hz,PSet.subset_iff.mpr fun _ h => ((r _).mp h).1,⟨_,hi,?_⟩,?_,?_⟩
  · intro t h
    obtain ⟨_,_,e,_,v⟩ := ((r _).mp h).2
    exact ⟨_,ha,_,cut _ v,e⟩
  · intro t h
    obtain ⟨_,hx,e,_⟩ := ((r _).mp h).2
    exact ⟨_,hx,e⟩
  · intro x hx
    constructor
    · intro h
      obtain ⟨_,_,e',v⟩ := ((r _).mp h).2
      simpa only [BelowStage,PSet.Mem.congr_left (groundPair_inj e').2] using v
    · exact fun v => (r _).mpr ⟨(pr _).mpr ⟨_,ha,_,hx,.refl _⟩,_,hx,.refl _,v⟩

end IU1794.Extension.Internal.Ordinary.Total
end
