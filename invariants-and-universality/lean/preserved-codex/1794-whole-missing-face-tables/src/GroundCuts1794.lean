import InternalRelations1794

/-! Regular-open cuts on the literal coded order and the ground set of
partitions. Zero entries need no special case. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

def RefineCut (C R F p y : Obj.{u}) :=
  ∀ q ∈ C, pairSet q p ∈ R → ∃ r ∈ C, pairSet r q ∈ R ∧ pairSet r y ∈ F

def SingleOn (a b f : Obj.{u}) :=
  ∀ x ∈ a, ∀ y ∈ b, ∀ z ∈ b, pairSet x y ∈ f → pairSet x z ∈ f → y.Equiv z

def Deciding (C R K F : Obj.{u}) :=
  SingleOn C K F ∧
  (∀ p ∈ C, ∀ y ∈ K, pairSet p y ∈ F → ∀ q ∈ C, pairSet q p ∈ R → pairSet q y ∈ F) ∧
  ∀ q ∈ C, ∃ r ∈ C, pairSet r q ∈ R ∧ ∃ y ∈ K, pairSet r y ∈ F

def Partition (C R K F : Obj.{u}) :=
  (∀ z ∈ F, ∃ p ∈ C, ∃ y ∈ K, z.Equiv (pairSet p y)) ∧ Deciding C R K F ∧
  ∀ p ∈ C, ∀ y ∈ K, RefineCut C R F p y → pairSet p y ∈ F

def Partitions (V C R K D : Obj.{u}) :=
  ∀ F ∈ V, F ∈ D ↔ Partition C R K F

def PartitionCount (V C R K : Obj.{u}) :=
  ∃ D ∈ V, Partitions V C R K D ∧ SetBijection V K D

set_option maxHeartbeats 1600000 in
theorem Ground.cuts (d : Ground V) (hc : C ∈ V) (hr : R ∈ V) (hk : K ∈ V) :
    ∃ D ∈ V, Partitions V C R K D := by
  obtain ⟨W,hw,m⟩ := d.product hc hk
  obtain ⟨S,hs,h⟩ := d.power hw
  have fm : Formula V (Partition C R K) := by
    unfold Partition Deciding SingleOn RefineCut
    ground_formula
  obtain ⟨_,hd,t⟩ := d.sep hs _ fm
  exact ⟨_,hd,fun F hf => (t F).trans ⟨And.right,fun he =>
    ⟨(h _ hf).mpr (PSet.subset_iff.mpr fun z hz => (m z).mpr (he.1 z hz)),he⟩⟩⟩

variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

theorem Context.refl (l : Context V C R g e k) (hp : p ∈ C) : pairSet p p ∈ R := by
  obtain ⟨i,ei⟩ := (l.o.carrier _).mp hp
  exact (PSet.Mem.congr_left (pairSet_congr ei ei)).mpr ((l.o.order i i).mpr le_rfl)

theorem Context.trans (l : Context V C R g e k) (hp : p ∈ C) (hq : q ∈ C) (hr : r ∈ C)
    (pq : pairSet p q ∈ R) (qr : pairSet q r ∈ R) : pairSet p r ∈ R := by
  obtain ⟨i,ei⟩ := (l.o.carrier _).mp hp
  obtain ⟨j,ej⟩ := (l.o.carrier _).mp hq
  obtain ⟨s,es⟩ := (l.o.carrier _).mp hr
  exact (PSet.Mem.congr_left (pairSet_congr ei es)).mpr ((l.o.order i s).mpr
    (((l.o.order _ _).mp ((PSet.Mem.congr_left (pairSet_congr ei ej)).mp pq)).trans
     ((l.o.order _ _).mp ((PSet.Mem.congr_left (pairSet_congr ej es)).mp qr))))

theorem Context.regularize (l : Context V C R g e k) (hk : K ∈ V) (hf : F ∈ V)
    (h : Deciding C R K F) :
    ∃ W ∈ V, Partition C R K W ∧
      (∀ p ∈ C, ∀ y ∈ K, pairSet p y ∈ W ↔ RefineCut C R F p y) ∧
      ∀ p ∈ C, ∀ y ∈ K, pairSet p y ∈ F → pairSet p y ∈ W := by
  have hc := l.c
  have hr := l.r
  have fm : Binary V (RefineCut C R F) := by unfold Binary RefineCut; ground_formula
  have ex : Compatible (RefineCut C R F) := by
    intro p y q z ep ey h
    simpa only [RefineCut,PSet.Mem.congr_left (pairSet_congr (.refl _) ep),
      PSet.Mem.congr_left (pairSet_congr (.refl _) ey)] using h
  obtain ⟨W,hw,w,m⟩ := l.d.relation hc hk _ fm ex
  have sub (p) (hp : p ∈ C) (y) (hy : y ∈ K) (he : pairSet p y ∈ F) : pairSet p y ∈ W :=
    (m _ hp _ hy).mpr fun q hq le => ⟨_,hq,l.refl hq,h.2.1 _ hp _ hy he _ hq le⟩
  refine ⟨_,hw,⟨w,⟨?_,?_,?_⟩,?_⟩,m,sub⟩
  · intro p hp y hy z hz u v
    obtain ⟨q,hq,qp,qy⟩ := (m _ hp _ hy).mp u _ hp (l.refl hp)
    obtain ⟨r,hr',rq,rz⟩ := (m _ hp _ hz).mp v _ hq qp
    exact h.1 _ hr' _ hy _ hz (h.2.1 _ hq _ hy qy _ hr' rq) rz
  · intro p hp y hy he q hq le
    exact (m _ hq _ hy).mpr fun r hr' rq =>
      (m _ hp _ hy).mp he _ hr' (l.trans hr' hq hp rq le)
  · intro q hq
    obtain ⟨_,ht,le,_,hy,he⟩ := h.2.2 _ hq
    exact ⟨_,ht,le,_,hy,sub _ ht _ hy he⟩
  · intro p hp y hy t
    refine (m _ hp _ hy).mpr fun q hq le => ?_
    obtain ⟨r,hr',rq,ry⟩ := t _ hq le
    obtain ⟨s,hs,sr,sy⟩ := (m _ hr' _ hy).mp ry _ hr' (l.refl hr')
    exact ⟨_,hs,l.trans hs hr' hq sr rq,sy⟩

end IU1794.Extension.Internal.Ordinary.Total
end
