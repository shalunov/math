import BranchStamps1794

/-! Assign distinct ordinal colors to all old bounded segments in one ground graph, then color the old sites for each branch. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {A U G B L : Obj.{u}}

structure ColorBook (V K M G Z B : Obj.{u}) : Prop where
  seq : G ∈ V
  starts : Starts K M G
  codes : Z ∈ V
  graph : B ∈ V
  fn : SetFunction Z K B
  inj : ∀ i ∈ K, ∀ x ∈ Z, ∀ y ∈ Z, pairSet x i ∈ B → pairSet y i ∈ B → x.Equiv y
  all : ∀ b ∈ V, ∀ y ∈ M, ∃ z ∈ Z, Stamp K G M b y z

theorem Ground.book (d : Ground V) (s : SingularData V K M) (q : GroundPower V K Q)
    (cf : ∀ y ∈ M, ¬Cofinal V y K) : ∃ G Z B, ColorBook V K M G Z B := by
  obtain ⟨G,hg,fn,h⟩ := s.sequence
  obtain ⟨U,hu,mu⟩ := s.up s.short
  obtain ⟨_,ht,prod⟩ := d.product (d.trans s.ground hu) s.ground
  obtain ⟨_,ha,p⟩ := d.power ht
  obtain ⟨_,hl,l⟩ := d.graph_order s q hu ht prod ha p
  obtain ⟨_,hz,r,m⟩ := d.bounded_graphs s hu ha hl l
  obtain ⟨_,hb,t,i⟩ := d.assignment s.ground s.ordinal hz m
  refine ⟨_,_,_,hg,⟨fn,h⟩,hz,hb,t,i,fun _ hv _ hy => ?_⟩
  obtain ⟨_,hw,sub,box,w⟩ := d.stamp s cf hg ⟨fn,h⟩ hu mu ht prod hv hy
  exact ⟨_,(r _).mpr ⟨(p _ hw).mpr sub,box⟩,w⟩

def Colored (K M G Z B W b x i : Obj.{u}) :=
  ∃ y ∈ M, pairSet x y ∈ W ∧ ∃ z ∈ Z, Stamp K G M b y z ∧ pairSet z i ∈ B

set_option maxHeartbeats 1500000 in
theorem ColorBook.table (c : ColorBook V K M G Z B)
    (d : Ground V) (s : SingularData V K M) (ha : A ∈ V)
    (hw : W ∈ V) (w : SetFunction A M W) (hb : b ∈ V) :
    ∃ F ∈ V, SetFunction A K F ∧ ∀ x ∈ A, ∀ i ∈ K, pairSet x i ∈ F ↔ Colored K M G Z B W b x i := by
  have hk := s.ground
  have hm := d.trans hk s.short
  have hg := c.seq
  have hz := c.codes
  have hB := c.graph
  have fm : Binary V (Colored K M G Z B W b) := by
    unfold Binary Colored Stamp BelowStage
    simp only [iff_iff_implies_and_implies]
    ground_formula
  have ex : Compatible (Colored K M G Z B W b) := by
    intro x y z t ex ey h
    simpa only [Colored,PSet.Mem.congr_left (pairSet_congr ex (.refl _)),
      PSet.Mem.congr_left (pairSet_congr (.refl _) ey)] using h
  obtain ⟨F,hf,p,r⟩ := d.relation ha hk _ fm ex
  refine ⟨_,hf,⟨p,fun x hx => ⟨?_,?_⟩⟩,r⟩
  · obtain ⟨_,hy,xy⟩ := (w.2 _ hx).1
    obtain ⟨_,ht,t⟩ := c.all _ hb _ hy
    obtain ⟨_,hi,m⟩ := (c.fn.2 _ ht).1
    exact ⟨_,hi,(r _ hx _ hi).mpr ⟨_,hy,xy,_,ht,t,m⟩⟩
  · intro i hi j hj f g
    obtain ⟨y,hy,xy,z,hz,p₁,m⟩ := (r _ hx _ hi).mp f
    obtain ⟨_,hy',xy',z₂,hz',p₂,m'⟩ := (r _ hx _ hj).mp g
    have eq := (w.2 _ hx).2 _ hy' _ hy xy' xy
    have z' := p₁.unique (s := z₂)
      (show Stamp K G M b y z₂ from (by simpa only [Stamp,BelowStage,PSet.Mem.congr_right eq] using p₂))
    exact (c.fn.2 _ hz').2 _ hi _ hj
      ((PSet.Mem.congr_left (pairSet_congr z' (.refl _))).mp m) m'

end IU1794.Extension.Internal.Ordinary.Total
end
