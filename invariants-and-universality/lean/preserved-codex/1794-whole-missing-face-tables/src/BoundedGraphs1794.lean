import FirstArrangement1794

/-! Ground functions of short domain have bounded range. Each fixed bound uses strictly fewer than K codes. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {O A : Obj.{u}}

def Box (O i z : Obj.{u}) := ∀ w ∈ z, ∃ x ∈ O, ∃ y ∈ i, w.Equiv (pairSet x y)

theorem SingularData.bounded (s : SingularData V K M) (co : ¬Cofinal V O K)
    (hz : z ∈ V) (fn : SetFunction O K z) : ∃ i ∈ K, Box O i z := by
  have n : ¬∀ i ∈ K, ∃ x ∈ O, ∃ y ∈ K, pairSet x y ∈ z ∧ i ∈ y :=
    fun h => co ⟨_,hz,fn,h⟩
  obtain ⟨i,r⟩ := not_forall.mp n
  obtain ⟨hi,miss⟩ := Classical.not_imp.mp r
  obtain ⟨_,_,_,v⟩ := s.sequence
  obtain ⟨_,_,j,hj,_,ij⟩ := v i hi
  refine ⟨_,hj,fun w hw => ?_⟩
  obtain ⟨x,hx,y,hy,e⟩ := fn.1 _ hw
  refine ⟨_,hx,y,?_,e⟩
  rcases s.ordinal.linear y hy i hi with t|t|t
  · exact (s.ordinal.element hj).trans ij t
  · exact (PSet.Mem.congr_left t).mpr ij
  · exact (miss ⟨_,hx,_,hy,(PSet.Mem.congr_left e).mp hw,t⟩).elim

def BoxFamily (A O i Y : Obj.{u}) := ∀ z, z ∈ Y ↔ z ∈ A ∧ Box O i z

theorem Ground.box_small (d : Ground V) (s : SingularData V K M) (ho : O ∈ K)
    (hi : i ∈ K) (hy : Y ∈ V) (ys : ∀ z ∈ Y, Box O i z) : ¬SetAtMost V K Y := by
  have hk := s.ground
  obtain ⟨T,ht,cart⟩ := d.product (d.trans hk ho) (d.trans hk hi)
  obtain ⟨S,hs,ps⟩ := d.power ht
  obtain ⟨j,hj,le⟩ := d.short_product s.ordinal hk s.limit ho hi ht cart
  obtain ⟨W,hw,pw,i',hi',b⟩ := s.limit _ hj
  have sub : Y ⊆ S := PSet.subset_iff.mpr fun z hz =>
    (ps _ (d.trans hy hz)).mpr (PSet.subset_iff.mpr fun w h =>
      (cart _).mpr (ys _ hz _ h))
  have q := d.power_le (d.trans hk hj) ht hw hs pw ps le
  have m := d.compose hy hs hw (d.inclusion hy hs sub) q
  exact fun n => s.initial _ hi' (d.compose hk hw (d.trans hk hi')
    (d.compose hk hy hw n m) b)

theorem Ground.graph_order (d : Ground V) (s : SingularData V K M)
    (q : GroundPower V K Q) (ho : O ∈ K)
    (ht : T ∈ V) (cart : Cartesian O K T) (ha : A ∈ V) (pa : FullSubsets V T A) :
    ∃ L ∈ V, Arrangement A L := by
  have hk := s.ground
  have ov := d.trans hk ho
  have ok := d.inclusion ov hk (PSet.subset_iff.mpr fun _ h => s.ordinal.trans ho h)
  have kk := d.inclusion hk hk (PSet.subset_iff.mpr fun _ h => h)
  have tk := d.square_le hk (s.square d) ov hk ok kk ht cart
  obtain ⟨S,hs,ps,_,hf,u,v,_⟩ := q.subsets
  have sq : SetAtMost V S Q := ⟨_,hf,fun x hx => (u.2 x hx).2,v⟩
  exact d.arrange ha q.ground q.ordinal (d.compose ha hs q.ground
    (d.power_le hk ht hs ha ps pa tk) sq)

end IU1794.Extension.Internal.Ordinary.Total
end
