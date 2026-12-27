import CodedRows1794

/-! Use exactly the graph expressing the old count of regular-open
partitions. Internal indices are collected before reading by the generic. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

structure Catalogue (V C R K D E : Obj.{u}) : Prop where
  colors : K ∈ V
  parts : D ∈ V
  listing : E ∈ V
  exact : Partitions V C R K D
  func : SetFunction K D E
  onto : ∀ W ∈ D, ∃ i ∈ K, pairSet i W ∈ E
  inj : ∀ W ∈ D, ∀ i ∈ K, ∀ j ∈ K, pairSet i W ∈ E → pairSet j W ∈ E → i.Equiv j

theorem catalogue_iff (hk : K ∈ V) :
    PartitionCount V C R K ↔ ∃ D E, Catalogue V C R K D E := by
  constructor
  · rintro ⟨D,hd,t,E,he,h,u,v⟩
    exact ⟨D,E,hk,hd,he,t,h,u,v⟩
  · rintro ⟨D,E,c⟩
    exact ⟨D,c.parts,c.exact,E,c.listing,c.func,c.onto,c.inj⟩

theorem Catalogue.part (c : Catalogue V C R K D E) (d : Ground V) (hw : W ∈ D) :
    Partition C R K W := (c.exact W (d.trans c.parts hw)).mp hw

set_option maxHeartbeats 1800000 in
theorem Context.collect_rows (l : Context V C R g e k) (c : Catalogue V C R K D E)
    (hj : J ∈ V) (ht : t ∈ V) (h : Decision J K g t f k) :
    ∃ Z ∈ V, SetFunction J K Z ∧
      ∀ x ∈ J, ∀ i ∈ K, pairSet x i ∈ Z ↔ ∃ W ∈ D, pairSet i W ∈ E ∧ RowCode C R K t x W := by
  have hd := c.parts
  have he := c.listing
  have hk := c.colors
  have hc := l.c
  have hr := l.r
  let m (x i : Obj.{u}) := ∃ W ∈ D, pairSet i W ∈ E ∧ RowCode C R K t x W
  have fm : Binary V m := by
    unfold Binary m RowCode tag3
    simp only [iff_iff_implies_and_implies]
    ground_formula
  have ex : Compatible m := by
    rintro x i z j ex ei ⟨_,hw,w,t'⟩
    refine ⟨_,hw,(PSet.Mem.congr_left (pairSet_congr ei (.refl _))).mp w,?_⟩
    simpa only [RowCode,tag3,PSet.Mem.congr_left (pairSet_congr
      (pairSet_congr ex (.refl _)) (.refl _))] using t'
  obtain ⟨Z,hz,w,r⟩ := l.d.relation hj hk m fm ex
  refine ⟨_,hz,⟨w,fun x hx => ⟨?_,?_⟩⟩,r⟩
  · obtain ⟨W,hw,pt,cod⟩ := l.row_code hk ht (l.d.trans hj hx) h hx
    have wd := (c.exact _ hw).mpr pt
    obtain ⟨_,hi,ew⟩ := c.onto _ wd
    exact ⟨_,hi,(r _ hx _ hi).mpr ⟨_,wd,ew,cod⟩⟩
  · intro i hi j hj' u v
    obtain ⟨_,hw,ew,tw⟩ := (r _ hx _ hi).mp u
    obtain ⟨_,hv,ev,tv⟩ := (r _ hx _ hj').mp v
    have eq := tw.unique tv (c.part l.d hw) (c.part l.d hv)
    exact c.inj _ hw _ hi _ hj' ew ((PSet.Mem.congr_left (pairSet_congr (.refl _) eq)).mpr ev)

def ReadIndex (D E g i y : Obj.{u}) :=
  ∃ W ∈ D, pairSet i W ∈ E ∧ ∃ p ∈ g, pairSet p y ∈ W

theorem Context.coded_function (l : Context V C R g e k) (c : Catalogue V C R K D E)
    (co : Collection V) (d : DenseImages e) (hj : J ∈ V)
    {Y : Type (u+1)} {v : Y → Obj.{u}} (w : Enumeration K v) (j₀ : Y)
    (hf : f ∈ byNames V C g) (fn : SetFunction J K f) :
    ∃ Z ∈ V, SetFunction J K Z ∧ ∀ x ∈ J, ∀ i ∈ K, pairSet x i ∈ Z →
      ∀ y ∈ K, pairSet x y ∈ f ↔ ReadIndex D E g i y := by
  obtain ⟨t,ht,h,r⟩ := l.partitions d co hj c.colors w j₀ hf fn
  obtain ⟨Z,hZ,u,m⟩ := l.collect_rows c hj ht h
  refine ⟨_,hZ,u,fun x hx i hi xi y hy => ?_⟩
  obtain ⟨W,hw,ew,cod⟩ := (m _ hx _ hi).mp xi
  obtain ⟨j,ej⟩ := (w.all _).mp hy
  obtain ⟨p,eq,hit⟩ := r x hx
  have pc := c.part l.d hw
  have he := l.row_piece d c.colors ht (l.d.trans hj hx) h hx pc cod (w.inside j)
  have rd := l.read_cut (l.d.trans c.parts hw) (l.d.trans c.colors (w.inside j)) pc.2.1 (w.inside j)
  rw [PSet.Mem.congr_left (pairSet_congr (.refl x) ej),← hit j,eq,← he,rd]
  constructor
  · rintro ⟨_,hg,ep⟩
    exact ⟨_,hw,ew,_,hg,(PSet.Mem.congr_left (pairSet_congr (.refl _) ej)).mpr ep⟩
  · rintro ⟨_,hu,eu,_,hg,ep⟩
    have e' := (c.func.2 _ hi).2 _ hw _ hu ew eu
    exact ⟨_,hg,(PSet.Mem.congr_right e').mpr
      ((PSet.Mem.congr_left (pairSet_congr (.refl _) ej)).mp ep)⟩

end IU1794.Extension.Internal.Ordinary.Total
end
