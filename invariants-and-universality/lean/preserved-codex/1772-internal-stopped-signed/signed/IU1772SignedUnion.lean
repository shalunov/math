import IU1772SignedGrow
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}

/-! Generic first graphs. The forcing relation on old vertices fixes
both edges and nonedges. No property of a named hull is used. -/
variable (W : Space M) (P : InternalForcing M)
    (hn : n ∈ M) (ht : t ∈ M) (hy : Pow M (prod t t) Y)

theorem decompose (hp : p ∈ (together W P (firstOrder W hn ht hy)).carrier) :
    ∃ q ∈ P.carrier, ∃ a f, pair a f ∈ first M n t Y ∧ p = pair q (pair a f) := by
  obtain ⟨q,hq,w,hw,rfl⟩ := mem_prod.mp hp
  obtain ⟨a,ha,f,hf,rfl,g⟩ := mem_pairSep.mp hw
  exact ⟨q,hq,a,f,rel_pair.mpr ⟨ha,hf,g⟩,rfl⟩

theorem restrict_graph (hp : pair p (pair a f) ∈ (together W P (firstOrder W hn ht hy)).carrier)
    (hq : pair q (pair b g) ∈ (together W P (firstOrder W hn ht hy)).carrier)
    (le : pair (pair p (pair a f)) (pair q (pair b g)) ∈ (together W P (firstOrder W hn ht hy)).orderCode) : Induced a f b g := by
  obtain ⟨u,v⟩ := pair_mem_prod.mp hp
  obtain ⟨w,r⟩ := pair_mem_prod.mp hq
  have l := (together_le W P (firstOrder W hn ht hy) u v w r).mp le
  obtain ⟨_,ha,_,hf,_⟩ := (first_iff hy).mp v
  obtain ⟨_,hb,_,hg,_⟩ := (first_iff hy).mp r
  exact (cmp_iff ha hf hb hg).mp (rel_pair.mp l.2).2.2

variable {G : Set (together W P (firstOrder W hn ht hy)).Conditions} (hG : Generic (together W P (firstOrder W hn ht hy)) G)
    {Z : Code (together W P (firstOrder W hn ht hy))} (hz : ReadsTable (together W P (firstOrder W hn ht hy)) (host M t (together W P (firstOrder W hn ht hy)).carrier) Z)
include hG hz

theorem union_induced (u : (together W P (firstOrder W hn ht hy)).Conditions) (hu : u ∈ G)
    (e : u.val = pair p (pair a f)) : Induced t (Z.get G) a f := by
  have k : pair p (pair a f) ∈ (together W P (firstOrder W hn ht hy)).carrier := e ▸ u.property
  obtain ⟨hp,ha⟩ := pair_mem_prod.mp k
  obtain ⟨s,am,_,fm,_⟩ := (first_iff hy).mp ha
  refine ⟨s,?_⟩
  intro x hx y hy'
  rw [hz hG]
  have xy := pair_mem_prod.mpr ⟨s hx,s hy'⟩
  constructor
  · rintro ⟨v,hv,b⟩
    obtain ⟨q,hq,c,l,hc,eq⟩ := decompose W P hn ht hy v.property
    have cp : pair q (pair c l) ∈ (together W P (firstOrder W hn ht hy)).carrier := pair_mem_prod.mpr ⟨hq,hc⟩
    obtain ⟨_,cm,_,lm,gs⟩ := (first_iff hy).mp hc
    rw [eq] at b
    have edge := (host_bit W xy cp (W.down P.carrier_mem hq) cm lm).mp b
    obtain ⟨xc,yc⟩ := pair_mem_prod.mp (gs.1 edge)
    obtain ⟨r,_,ru,rv⟩ := hG.directed hu hv
    obtain ⟨w,hw,d,g,hd,er⟩ := decompose W P hn ht hy r.property
    have rp : pair w (pair d g) ∈ (together W P (firstOrder W hn ht hy)).carrier := pair_mem_prod.mpr ⟨hw,hd⟩
    unfold InternalForcing.le at ru rv
    rw [er,e] at ru
    rw [er,eq] at rv
    exact ((restrict_graph W P hn ht hy rp k ru).2 x hx y hy').mp
      (((restrict_graph W P hn ht hy rp cp rv).2 x xc y yc).mpr edge)
  · intro l
    refine ⟨u,hu,?_⟩
    rw [e]
    exact (host_bit W xy k (W.down P.carrier_mem hp) am fm).mpr l

theorem union_graph (hd : D ∈ M) (dn : D ∈ n) (hi : i ∈ D) (reg : Regular M n) :
    ReflexiveGraph t (Z.get G) := by
  have flip {x y} (h : pair x y ∈ Z.get G) : pair y x ∈ Z.get G := by
    obtain ⟨v,hv,b⟩ := (hz hG _).mp h
    obtain ⟨q,hq,c,l,hc,eq⟩ := decompose W P hn ht hy v.property
    have cp : pair q (pair c l) ∈ (together W P (firstOrder W hn ht hy)).carrier := pair_mem_prod.mpr ⟨hq,hc⟩
    obtain ⟨_,cm,_,lm,gs⟩ := (first_iff hy).mp hc
    rw [eq] at b
    have edge := (host_bit W (rel_pair.mp b).1 cp (W.down P.carrier_mem hq) cm lm).mp b
    obtain ⟨xc,yc⟩ := pair_mem_prod.mp (gs.1 edge)
    exact ((union_induced W P hn ht hy hG hz v hv eq).2 y yc x xc).mpr (gs.2.2 x xc y yc edge)
  refine ⟨?_,?_,fun _ _ _ _ => ⟨flip,flip⟩⟩
  · intro a ha
    obtain ⟨u,_,b⟩ := (hz hG _).mp ha
    exact (rel_pair.mp b).1
  intro z ht'
  rw [hz hG,← yes_read W hG (host_mem W ht (together W P (firstOrder W hn ht hy)).carrier_mem) (W.pairing (W.down ht ht') (W.down ht ht'))]
  obtain ⟨r,hr⟩ := hG.nonempty
  refine ⟨r,hr,?_⟩
  intro q hq _ neg
  obtain ⟨p,hp,a,f,ha,rfl⟩ := decompose W P hn ht hy hq
  obtain ⟨b,g,hb,ind,gg⟩ := grow W hd dn hi hn reg ht hy ht' ha
  obtain ⟨_,am,_,fm,_⟩ := (first_iff hy).mp ha
  obtain ⟨_,bm,_,gm,_⟩ := (first_iff hy).mp hb
  have cp : pair p (pair b g) ∈ (together W P (firstOrder W hn ht hy)).carrier := pair_mem_prod.mpr ⟨hp,hb⟩
  have le : pair (pair b g) (pair a f) ∈ (firstOrder W hn ht hy).orderCode :=
    rel_pair.mpr ⟨hb,ha,(cmp_iff bm gm am fm).mpr ind⟩
  exact neg _ cp ((together_le W P (firstOrder W hn ht hy) hp hb hp ha).mpr ⟨P.refl ⟨p,hp⟩,le⟩)
    ⟨_,cp,(together W P (firstOrder W hn ht hy)).refl ⟨_,cp⟩,(host_bit W (pair_mem_prod.mpr ⟨ht',ht'⟩) cp
      (W.down P.carrier_mem hp) bm gm).mpr gg⟩

end MixedBV.Ground.Relative.Native.Signed
end
