import IU11121RecursiveFill
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {M : V.obj}
variable (slot : Slot V i k K J M) (sc : Schedule V F f g Y D M r)
variable (cw : V.InfiniteCard w) (nw : V.Next w k) (clock : Clock V k i Z f g)
    (pr : ProdSet V.toSets d k Z)
    (sup : ∀ x, V.mem x i → V.sub (V.app F x) k ∧ V.AtMost (V.app F x) w)
    (mf : V.Map F i X)

include slot sc clock pr mf in
theorem seed (ord : V.Ordinal k) (total : ∀ n, V.mem n k → ∃ v, V.atPair r n v)
    (dd : V.sub D d) (my : V.Map Y k i) :
    ∃ α color s, Selected V i k F Y D α color s := by
  obtain ⟨α,color,ma,inj,mc,read⟩ := select_indices slot sc clock ord total
  obtain ⟨T,hT⟩ := V.relate i i (push α (V.env Y))
    (fun z => ∃ a, V.atPair (z 2) (z 0) a ∧ V.atPair (z 3) a (z 1)) (by sets16410)
  obtain ⟨s,ms,val⟩ := select hT (by
    intro x m
    have h := my.2 _ (ma.2 _ m).1
    exact ⟨_,h.1,_,(ma.2 _ m).2,h.2⟩)
  have eval (x) (hx : V.mem x i) : V.app s x = V.app Y (V.app α x) := by
    obtain ⟨a,h,m⟩ := val _ hx
    change V.atPair α x a at h
    rw [map_at ma h]
    exact (map_at my m).symm
  refine ⟨α,color,s,ma,inj,mc,ms,?_,?_⟩
  · intro x hx
    exact ⟨(sc.2.2.1 _ _ _ _ (read _ hx)).1.1 _ (mf.2 _ hx).2,eval _ hx⟩
  intro a j ha hj
  have tg := clock.2.1.2 _ ((prod_mem pr).mpr ⟨dd _ ha,hj⟩)
  obtain ⟨x,b,l,e⟩ := extract slot sc _ (total _ tg.1)
  have hx := (in_slot slot sc e).2.1
  obtain ⟨eq,y,by',hit⟩ := (sc.2.2.1 _ _ _ _ e).1.2.2 _ _ _ tg.2 rfl ha
  obtain ⟨ab,cl⟩ := (consistent slot sc ord (read _ hx) e).1 rfl
  refine ⟨x,hx,cl.trans eq,?_⟩
  rw [eval _ hx,ab,map_at my by']
  exact hit

theorem schedule_seed (cw : V.InfiniteCard w) (nw : V.Next w k)
    (mi : V.AtMost i k) (md : V.AtMost d k) (ne : ∃ x, V.mem x i)
    (mf : V.Map F i X)
    (sup : ∀ x, V.mem x i → V.sub (V.app F x) k ∧ V.AtMost (V.app F x) w)
    (my : V.Map Y k i) :
    ∃ D α color s, (∀ a, V.mem a D ↔ V.mem a d ∧ Ample V w k i Y a) ∧
      Selected V i k F Y D α color s := by
  have inf : V.InfiniteCard k := by
    refine ⟨nw.1,.inr ?_⟩
    rcases cw.2 with e|m
    · exact e ▸ nw.2.1
    exact nw.1.1.1 _ nw.2.1 _ m
  obtain ⟨D,hD⟩ := V.cut d (push w (push k (push i (V.env Y))))
    (fun z => Ample V (z 1) (z 2) (z 3) (z 4) (z 0)) (by unfold Ample; sets16410)
  obtain ⟨Z,hZ⟩ := V.cartesian d k
  obtain ⟨f,g,clk⟩ := clock inf mi (prod_size inf hZ md (V.refl_bound k))
  obtain ⟨K,hK⟩ := V.cartesian k k
  obtain ⟨J,hJ⟩ := V.cartesian i K
  obtain ⟨M,hM⟩ := V.cartesian k J
  have sl : Slot V i k K J M := ⟨hK,hJ,hM⟩
  obtain ⟨r,sc⟩ := schedule V F f g Y D M
  have total := filled sl sc cw nw clk hZ sup mf ne (fun _ m => ((hD _).mp m).2)
  obtain ⟨α,color,s,h⟩ := seed sl sc clk hZ mf nw.1.1 total (fun _ m => ((hD _).mp m).1) my
  exact ⟨D,α,color,s,hD,h⟩

end
end IU11121.Spectra.Recursive
