import GroundCuts1794

/-! Regularization is exactly comparison with the join of the determining
conditions, on either of the given presentations. -/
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

def joinCut (e : Presentation P B) (k : P → Obj.{u}) (F y : Obj.{u}) : B :=
  ⨆ p : {p : P // pairSet (k p) y ∈ F}, e.image p.val

namespace Context
variable (l : Context V C R g e k)
include l

theorem cut_iff (h : Deciding C R K F) (hy : y ∈ K) (u : P) :
    e.image u ≤ joinCut e k F y ↔ RefineCut C R F (k u) y := by
  constructor
  · intro le q hq qu
    obtain ⟨i,ei⟩ := (l.o.carrier _).mp hq
    have iu := (l.o.order i u).mp ((PSet.Mem.congr_left (pairSet_congr ei (.refl _))).mp qu)
    obtain ⟨w,r,ri,rw⟩ := pick_sup
      (fun p : {p : P // pairSet (k p) y ∈ F} => e.image p.val) ((e.mono iu).trans le)
    exact ⟨_,l.o.inside r,(PSet.Mem.congr_left (pairSet_congr (.refl _) ei)).mpr
      ((l.o.order _ _).mpr ri),h.2.1 _ (l.o.inside _) _ hy w.property _
        (l.o.inside r) ((l.o.order _ _).mpr (l.ref _ _ rw))⟩
  · intro d
    apply below_iff.mpr
    intro v vu
    obtain ⟨r,hr,rv,ry⟩ := d _ (l.o.inside v) ((l.o.order _ _).mpr vu)
    obtain ⟨w,ew⟩ := (l.o.carrier _).mp hr
    have m := (PSet.Mem.congr_left (pairSet_congr ew (.refl _))).mp ry
    exact ⟨w,(l.o.order w v).mp ((PSet.Mem.congr_left (pairSet_congr ew (.refl _))).mp rv),
      le_iSup_of_le ⟨w,m⟩ le_rfl⟩

theorem part_iff (h : Partition C R K F) (hy : y ∈ K) (u : P) :
    e.image u ≤ joinCut e k F y ↔ pairSet (k u) y ∈ F :=
  (l.cut_iff h.2.1 hy u).trans ⟨h.2.2 _ (l.o.inside _) _ hy,fun he _ hq qu =>
    ⟨_,hq,l.refl hq,h.2.1.2.1 _ (l.o.inside _) _ hy he _ hq qu⟩⟩

theorem cuts_equal (d : DenseImages e) (h : Partition C R K F)
    (w : Partition C R K W) :
    F.Equiv W ↔ ∀ y ∈ K, joinCut e k F y = joinCut e k W y := by
  constructor
  · intro eq y hy
    exact le_antisymm (d.below fun u hu => (l.part_iff w hy u).mpr
      ((PSet.Mem.congr_right eq).mp ((l.part_iff h hy u).mp hu)))
      (d.below fun u hu => (l.part_iff h hy u).mpr
        ((PSet.Mem.congr_right eq).mpr ((l.part_iff w hy u).mp hu)))
  intro he
  have m (p) (hp : p ∈ C) (y) (hy : y ∈ K) : pairSet p y ∈ F ↔ pairSet p y ∈ W := by
    obtain ⟨u,eu⟩ := (l.o.carrier _).mp hp
    rw [PSet.Mem.congr_left (pairSet_congr eu (.refl y)),PSet.Mem.congr_left (pairSet_congr eu (.refl y)),← l.part_iff h hy,
      ← l.part_iff w hy,he _ hy]
  apply PSet.Mem.ext
  intro z
  constructor
  · intro hz
    obtain ⟨_,hp,_,hy,ez⟩ := h.1 _ hz
    exact (PSet.Mem.congr_left ez).mpr ((m _ hp _ hy).mp ((PSet.Mem.congr_left ez).mp hz))
  · intro hz
    obtain ⟨_,hp,_,hy,ez⟩ := w.1 _ hz
    exact (PSet.Mem.congr_left ez).mpr ((m _ hp _ hy).mpr ((PSet.Mem.congr_left ez).mp hz))

theorem read_cut (hf : F ∈ V) (hy : y ∈ V) (h : Deciding C R K F) (hyk : y ∈ K) :
    selected e k g (joinCut e k F y) ↔ ∃ p ∈ g, pairSet p y ∈ F := by
  constructor
  · rintro ⟨u,hu,le⟩
    have fm : Formula V (fun p : Obj.{u} => pairSet p y ∈ F) := by ground_formula
    rcases l.decide _ fm with ⟨_,hp,hp'⟩|⟨v,hv,hn⟩
    · exact ⟨_,hp,hp'⟩
    obtain ⟨s,_,su,sv⟩ := l.directed hu hv
    obtain ⟨q,hq,qs,qy⟩ := (l.cut_iff h hyk u).mp le _ (l.o.inside _) ((l.o.order _ _).mpr su)
    obtain ⟨j,ej⟩ := (l.o.carrier _).mp hq
    have js := (l.o.order j s).mp ((PSet.Mem.congr_left (pairSet_congr ej (.refl _))).mp qs)
    exact (hn _ (js.trans sv) ((PSet.Mem.congr_left (pairSet_congr ej (.refl _))).mp qy)).elim
  · rintro ⟨p,hp,m⟩
    obtain ⟨u,eu⟩ := (l.o.carrier _).mp (PSet.subset_iff.mp l.gen.1 hp)
    exact ⟨u,(PSet.Mem.congr_left eu).mp hp,le_iSup_of_le
      ⟨u,(PSet.Mem.congr_left (pairSet_congr eu (.refl _))).mp m⟩ le_rfl⟩

end Context

end IU1794.Extension.Internal.Ordinary.Total
end
