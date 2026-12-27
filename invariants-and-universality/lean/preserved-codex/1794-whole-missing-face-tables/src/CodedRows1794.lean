import OrderPartitions1794

/-! Turn each decision row into a partition in V, with its exact original
Boolean values and the readback on the same generic. -/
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

def RowCode (C R K t x W : Obj.{u}) :=
  ∀ p ∈ C, ∀ y ∈ K, pairSet p y ∈ W ↔
    ∀ q ∈ C, pairSet q p ∈ R → ∃ r ∈ C, pairSet r q ∈ R ∧ tag3 x y r ∈ t

theorem RowCode.unique (m : RowCode C R K t x W) (n : RowCode C R K t x F)
    (hw : Partition C R K W) (hf : Partition C R K F) : W.Equiv F := by
  have e (p) (hp : p ∈ C) (y) (hy : y ∈ K) := (m _ hp _ hy).trans (n _ hp _ hy).symm
  apply PSet.Mem.ext
  intro z
  constructor
  · intro hz
    obtain ⟨_,hp,_,hy,ez⟩ := hw.1 _ hz
    exact (PSet.Mem.congr_left ez).mpr ((e _ hp _ hy).mp ((PSet.Mem.congr_left ez).mp hz))
  · intro hz
    obtain ⟨_,hp,_,hy,ez⟩ := hf.1 _ hz
    exact (PSet.Mem.congr_left ez).mpr ((e _ hp _ hy).mpr ((PSet.Mem.congr_left ez).mp hz))

theorem Context.row_graph (l : Context V C R g e k) (hk : K ∈ V) (ht : t ∈ V)
    (hx : x ∈ V) (h : Decision J K g t f k) (hxj : x ∈ J) :
    ∃ F ∈ V, Deciding C R K F ∧ ∀ p ∈ C, ∀ y ∈ K, pairSet p y ∈ F ↔ tag3 x y p ∈ t := by
  have fm : Binary V (fun p y => tag3 x y p ∈ t) := by unfold Binary tag3; ground_formula
  obtain ⟨F,hF,_,r⟩ := l.d.relation l.c hk _ fm (fun _ _ _ _ ep ey =>
    (PSet.Mem.congr_left (pairSet_congr (pairSet_congr (.refl _) ey) ep)).mp)
  have eq (p) (hp : p ∈ C) (i : P) (ei : p.Equiv (k i)) (y) (hy : y ∈ K) :
      pairSet p y ∈ F ↔ tag3 x y (k i) ∈ t :=
    (r _ hp _ hy).trans (PSet.Mem.congr_left (pairSet_congr (.refl _) ei))
  refine ⟨F,hF,⟨?_,?_,?_⟩,r⟩
  · intro p hp y hy z hz a b
    obtain ⟨i,ei⟩ := (l.o.carrier _).mp hp
    exact h.unique _ hxj i _ hy _ hz ((eq _ hp i ei _ hy).mp a) ((eq _ hp i ei _ hz).mp b)
  · intro p hp y hy a q hq le
    obtain ⟨i,ei⟩ := (l.o.carrier _).mp hp
    obtain ⟨j,ej⟩ := (l.o.carrier _).mp hq
    exact (eq _ hq j ej _ hy).mpr (h.down _ hxj _ hy i j
      ((l.o.order _ _).mp ((PSet.Mem.congr_left (pairSet_congr ej ei)).mp le))
      ((eq _ hp i ei _ hy).mp a))
  · intro q hq
    obtain ⟨j,ej⟩ := (l.o.carrier _).mp hq
    obtain ⟨_,hy,s,sj,m⟩ := h.dense _ hxj j
    exact ⟨_,l.o.inside s,(PSet.Mem.congr_left (pairSet_congr (.refl _) ej)).mpr
      ((l.o.order _ _).mpr sj),_,hy,(r _ (l.o.inside s) _ hy).mpr m⟩

theorem Context.row_code (l : Context V C R g e k) (hk : K ∈ V) (ht : t ∈ V)
    (hx : x ∈ V) (h : Decision J K g t f k) (hxj : x ∈ J) :
    ∃ W ∈ V, Partition C R K W ∧ RowCode C R K t x W := by
  obtain ⟨F,hF,u,r⟩ := l.row_graph hk ht hx h hxj
  obtain ⟨W,hW,v,m,_⟩ := l.regularize hk hF u
  refine ⟨_,hW,v,fun p hp y hy => (m _ hp _ hy).trans ?_⟩
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    exists_congr fun _ => and_congr_right fun hr => and_congr_right fun _ => r _ hr _ hy

theorem Context.row_piece (l : Context V C R g e k) (d : DenseImages e)
    (hk : K ∈ V) (ht : t ∈ V) (hx : x ∈ V) (h : Decision J K g t f k)
    (hxj : x ∈ J) (w : Partition C R K W) (m : RowCode C R K t x W) (hy : y ∈ K) :
    joinCut e k W y = piece e k t x y := by
  obtain ⟨F,_,u,r⟩ := l.row_graph hk ht hx h hxj
  have eq (i : P) : e.image i ≤ joinCut e k W y ↔ e.image i ≤ joinCut e k F y := by
    rw [l.part_iff w hy,m _ (l.o.inside i) _ hy,l.cut_iff u hy]
    exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      exists_congr fun _ => and_congr_right fun hr => and_congr_right fun _ => (r _ hr _ hy).symm
  apply Eq.trans (le_antisymm (d.below fun i => (eq i).mp) (d.below fun i => (eq i).mpr))
  exact le_antisymm (iSup_le fun i => le_iSup_of_le
    ⟨i.val,(r _ (l.o.inside _) _ hy).mp i.property⟩ le_rfl)
    (iSup_le fun i => le_iSup_of_le ⟨i.val,(r _ (l.o.inside _) _ hy).mpr i.property⟩ le_rfl)

end IU1794.Extension.Internal.Ordinary.Total
end
