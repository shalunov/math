import MatrixGraph1794

/-! Use the partition indices of each characteristic function as a ground code for a real. -/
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
variable {O : Obj.{u}}

theorem repr_enum (K : Obj.{u}) : Enumeration K (@repr K K) :=
  ⟨fun _ => ⟨repr_all K,fun ⟨i,e⟩ => (PSet.Mem.congr_left e).mpr (repr_mem i)⟩,
   fun _ _ => repr_inj⟩

def CatalogBit (K D E a w x p : Obj.{u}) :=
  ∃ i ∈ K, pairSet x i ∈ w ∧ ∃ W ∈ D, pairSet i W ∈ E ∧ pairSet p a ∈ W

theorem Ground.real_matrix (d : Ground V) (c : Catalogue V C R K D E) (hc : C ∈ V)
    (hz : Z ∈ V) (ho : O ∈ V) (ha : a ∈ K) :
    ∃ H ∈ V, ∀ w ∈ Z, ∀ x ∈ O, ∀ p ∈ C, tag3 w x p ∈ H ↔ CatalogBit K D E a w x p := by
  obtain ⟨_,hs,m⟩ := d.product hz ho
  obtain ⟨_,ht,n⟩ := d.product hs hc
  have hk := c.colors
  have hd := c.parts
  have he := c.listing
  have av := d.trans hk ha
  have fm : Formula V (fun z : Obj.{u} => ∃ w ∈ Z, ∃ x ∈ O, ∃ p ∈ C,
      z.Equiv (tag3 w x p) ∧ CatalogBit K D E a w x p) := by
    unfold tag3 CatalogBit
    ground_formula
  obtain ⟨H,hh,h⟩ := d.sep ht _ fm
  refine ⟨_,hh,fun w hw x hx p hp => ?_⟩
  rw [h]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,eq,u⟩
    obtain ⟨e',ep⟩ := groundPair_inj eq
    obtain ⟨ew,ex⟩ := groundPair_inj e'
    simpa only [CatalogBit,PSet.Mem.congr_right ew,
      PSet.Mem.congr_left (pairSet_congr ex (.refl _)),
      PSet.Mem.congr_left (pairSet_congr ep (.refl _))] using u
  · exact fun t => ⟨(n _).mpr ⟨_,(m _).mpr ⟨_,hw,_,hx,.refl _⟩,_,hp,.refl _⟩,
      _,hw,_,hx,_,hp,.refl _,t⟩

theorem Producer.real_at_most (p : Producer V C R g e k)
    (s : SingularData V K M) (q : GroundPower V K Q)
    (count : PartitionCount V C R K) (ho : O ∈ K) (co : ¬Cofinal V O K)
    (hs : S ∈ byNames V C g) (sub : FullSubsets (byNames V C g) O S) :
    SetAtMost (byNames V C g) S K := by
  have l := p.context
  have old := PSet.subset_iff.mp p.old
  have ov := l.d.trans s.ground ho
  obtain ⟨D,E,c⟩ := (catalogue_iff s.ground).mp count
  obtain ⟨Z,hz,⟨_,ht,r⟩,all⟩ := l.d.count_sequences s q ho co
  obtain ⟨H,hh,h⟩ := l.d.real_matrix c l.c hz ov s.short
  obtain ⟨F,hf,fn,m⟩ := p.read_matrix hz ov hh hs sub
  refine l.compose hs (old hz) (old s.ground) ⟨_,hf,fun w hw => (fn.2 _ hw).2,?_⟩
    ⟨_,old ht,r⟩
  intro y hy
  obtain ⟨_,hb,ne⟩ := s.two
  obtain ⟨_,ha,fa,t⟩ := l.characteristic (old ov) (old s.ground) (p.transitive hs hy)
    s.short hb ne
  obtain ⟨i₀,_⟩ := repr_all K s.short
  obtain ⟨w,hw,fw,u⟩ := l.coded_function c p.collection p.dense ov (repr_enum K) i₀ ha fa
  have wz := all w hw fw
  refine ⟨_,wz,(m _ wz _ hy).mpr fun x hx => ?_⟩
  obtain ⟨i,hi,xi⟩ := (fw.2 x hx).1
  rw [← t x hx,u _ hx _ hi xi _ s.short]
  constructor
  · rintro ⟨_,hW,ew,_,hp,v⟩
    exact ⟨_,hp,(h _ wz _ hx _ (PSet.subset_iff.mp l.gen.1 hp)).mpr ⟨_,hi,xi,_,hW,ew,v⟩⟩
  · rintro ⟨_,hp,v⟩
    obtain ⟨j,hj,xj,_,hW,ew,pa⟩ := (h _ wz _ hx _ (PSet.subset_iff.mp l.gen.1 hp)).mp v
    have ej := (fw.2 _ hx).2 _ hj _ hi xj xi
    exact ⟨_,hW,(PSet.Mem.congr_left (pairSet_congr ej (.refl _))).mp ew,_,hp,pa⟩

end IU1794.Extension.Internal.Ordinary.Total
end
