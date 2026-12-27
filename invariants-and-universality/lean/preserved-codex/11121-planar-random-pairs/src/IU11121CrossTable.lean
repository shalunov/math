import IU11121SplitSlots
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

def Mix (V : ZFCModel.{0}) (a x p d e : V.obj) :=
  ∀ r, V.mem r e ↔ V.mem r a ∧ V.mem r x ∧ V.mem (V.app p r) d

variable {aa dd ee : V.obj}
theorem read_both (sx : Space V j x) (sy : Space V i y) (mh : V.Map h i j)
    (mp : V.Map p x y) (rp : View V x i h p)
    (uj : V.sub u j) (vi : V.sub v i) (wj : V.sub w j) (sw : Slots V u v h w)
    (ax : V.sub a x) (dy : V.sub d y) (ca : Controls V x a u) (cd : Controls V y d v)
    (ta : Table V u a aa) (td : Table V v d dd) (te : Table V w e ee)
    (mix : Mix V a x p d e) (mt : V.Map t w V.two) (ml : V.Map l u V.two)
    (ms : V.Map s v V.two) (lt : V.sub l t) (cp : Copies V h t v s) :
    V.mem t ee ↔ V.mem l aa ∧ V.mem s dd := by
  have read (z) (hz : V.mem z x) (tz : V.sub t z) :
      V.mem z e ↔ V.mem l aa ∧ V.mem s dd := by
    have mz := (sx _).mp hz
    have py := (mp.2 _ hz).1
    have le : V.sub s (V.app p z) := by
      apply (graph_sub (V := V) ms ((sy _).mp py) vi).mpr
      intro n hn
      rw [rp z hz _ (vi _ hn),(graph_sub (V := V) mt mz wj).mp tz _ (sw.right _ hn),
        (copies_iff mh mt ms vi sw.right).mp cp _ hn]
    rw [mix,and_iff_right hz,evaluates sx ax uj ca ta hz ml (join_sub (V := V) lt tz),
      evaluates sy dy vi cd td py ms le]
  constructor
  · intro z
    obtain ⟨_,q,hq,tq⟩ := (te _).mp z
    exact (read q ((mix _).mp hq).2.1 tq).mp hq
  intro z
  obtain ⟨q,mq,hq⟩ := pad (V := V) wj mt
  have tq := (graph_sub (V := V) mt mq wj).mpr fun n hn => (hq _ (wj _ hn)).1 hn
  exact (te _).mpr ⟨mt,q,(read _ ((sx _).mpr mq) tq).mpr z,tq⟩

theorem table_tensor (sx : Space V j x) (sy : Space V i y) (mh : V.Map h i j)
    (ih : V.InjOn h i) (mp : V.Map p x y) (rp : View V x i h p)
    (uj : FiniteSubset V.toSets u j) (vi : FiniteSubset V.toSets v i)
    (wj : FiniteSubset V.toSets w j) (sw : Slots V u v h w) (dis : Away V h i u)
    (ax : V.sub a x) (dy : V.sub d y) (ca : Controls V x a u) (cd : Controls V y d v)
    (ta : Table V u a aa) (td : Table V v d dd) (te : Table V w e ee)
    (mix : Mix V a x p d e) :
    number V ee = number V aa * number V dd := by
  obtain ⟨z,pr⟩ := V.cartesian aa dd
  have fa := table_small uj.2 ta
  have fd := table_small vi.2 td
  rw [← prod_count fa fd pr]
  apply (number_eq (table_small wj.2 te) (finite_prod fa fd pr)).mp
  obtain ⟨R,hR⟩ := V.relate ee z (push h (V.env v)) (fun b =>
    ∃ l s, b 1 = V.ordered l s ∧ V.sub l (b 0) ∧ Copies V (b 2) (b 0) (b 3) s) (by
      unfold Copies; sets16410)
  obtain ⟨F,mF,out⟩ := select hR (by
    intro t ht
    have mt := ((te _).mp ht).1
    obtain ⟨l,ml,lt⟩ := restricted (V := V) mt sw.left
    obtain ⟨s,ms,cp⟩ := copy_map (V := V) mh mt vi.1 sw.right
    have bl := (read_both sx sy mh mp rp uj.1 vi.1 wj.1 sw ax dy ca cd ta td te mix mt ml ms lt cp).mp ht
    exact ⟨_,(pr _).mpr ⟨_,_,bl.1,bl.2,rfl⟩,l,s,rfl,lt,cp⟩)
  have data (t) (ht : V.mem t ee) :
      ∃ l s, V.app F t = V.ordered l s ∧ V.Map l u V.two ∧ V.Map s v V.two ∧
        V.sub l t ∧ Copies V h t v s := by
    obtain ⟨l,s,eq,sub,cp⟩ := out _ ht
    obtain ⟨l',s',hl,hs,eq'⟩ := (pr _).mp (mF.2 _ ht).1
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (eq.symm.trans eq')
    exact ⟨_,_,eq,((ta _).mp hl).1,((td _).mp hs).1,sub,cp⟩
  refine ⟨F,mF,?_,?_⟩
  · intro t r ht hr eq
    obtain ⟨l,s,le,ml,ms,lt,ct⟩ := data t ht
    obtain ⟨l',s',re,_,_,lr,cr⟩ := data r hr
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (le.symm.trans (eq.trans re))
    have mt := ((te _).mp ht).1
    have mr := ((te _).mp hr).1
    apply V.map_ext mt mr
    intro a ha
    rcases (sw a).mp ha with hu|⟨n,hn,rfl⟩
    · exact (map_at mt (lt _ (ml.2 _ hu).2)).trans (map_at mr (lr _ (ml.2 _ hu).2)).symm
    exact ((copies_iff mh mt ms vi.1 sw.right).mp ct n hn).symm.trans
      ((copies_iff mh mr ms vi.1 sw.right).mp cr n hn)
  intro z hz
  obtain ⟨l,s,hl,hs,rfl⟩ := (pr _).mp hz
  have ml := ((ta _).mp hl).1
  have ms := ((td _).mp hs).1
  obtain ⟨t,mt,lt,cp⟩ := fuse_slots vi.1 mh ih sw dis ml ms
  have ht := (read_both sx sy mh mp rp uj.1 vi.1 wj.1 sw ax dy ca cd ta td te mix mt ml ms lt cp).mpr ⟨hl,hs⟩
  obtain ⟨l',s',eq,ml',ms',lt',cp'⟩ := data _ ht
  refine ⟨t,ht,eq.trans (congrArg₂ V.ordered (sub_unique (V := V) ml' ml mt lt' lt) ?_)⟩
  exact V.map_ext ms' ms fun n hn => ((copies_iff mh mt ms' vi.1 sw.right).mp cp' _ hn).trans
    ((copies_iff mh mt ms vi.1 sw.right).mp cp _ hn).symm

end
end IU11121.ProductSpace
