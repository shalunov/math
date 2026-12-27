import IU892RationalOrder
import IU891CoinSpace
import IU891SectionReadout

/-! Transfer an actual coded comeager condition to a meager exception
    in the graph topology, with all word lengths internal. -/
open IU823FO IU881 Classical
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_inj encode_decode
  decode decode_encode binary_iff vEncode vDecode)
open IU.SmallTests (MapTo Get HasBoth Graph Sub MeagerIn Nowhere Word Thin)
open IU821FO (OpenAt AllOpen Dense Agree InCyl Cyl)
noncomputable section
namespace IU891.Timed
universe u
attribute [local instance] structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {a b c d f g s t r x y : M.obj} {n : N M} {u v w : Real M}

theorem bit_mem (z : Real M) : M.mem (encode z) (bits M) := (bits_spec _).mpr (encode_binary z)

theorem graph_real (z : Real M) : Maps M M.omega M.two (encode z) :=
  (cantor_iff (graph_cantor M) _).mp (bit_mem z)

theorem sub_agrees (h : MapTo s n.v M.two) (e : Sub s (encode u)) :
    Sub s (encode v) ↔ Agree v u n := by
  rw [prefix_read h (graph_real u) e (graph_real v)]
  refine Iff.trans ?_ (IU862.Native.Bridge.agrees_iff v u n)
  exact forall_congr' fun _ => imp_congr_right fun _ =>
    forall_congr' fun _ => iff_congr app_get.symm app_get.symm

def missed (u : Real M) (j : N M) :=
  cut M (bits M) fun r => ¬ OpenAt u j (decode M r)

theorem missed_spec (j : N M) (r : M.obj) :
    M.mem r (missed u j) ↔ M.mem r (bits M) ∧ ¬ OpenAt u j (decode M r) :=
  mem_cut _ (IU821FO.openD (RV.const u) (Num.const j) (vDecode (V.root M))).neg r

theorem missed_nowhere (h : Dense u) (j : N M) :
    Nowhere (missed u j) (bits M) M.omega := by
  refine ⟨fun x hx => ((missed_spec _ _).mp hx).1,?_⟩
  intro t ht
  obtain ⟨k,r,hk,hm,hr,e⟩ := word_extends ht
  obtain ⟨z,rfl⟩ := binary_iff.mp ((binary_mem (graph_cantor M) r).mp
    ((cantor_iff (graph_cantor M) _).mpr hr))
  let n : N M := ⟨k,hk⟩
  obtain ⟨y,hy,w,g,q⟩ := h j (Cyl z n)
  have sy : Sub t (encode y) := (sub_agrees (n:=n) hm e).mpr
    (fun i l => (IU821FO.agreeCyl hy i l).symm)
  let m := plus n (lo w)
  obtain ⟨s,hs,p⟩ := short_exists (graph_real y) m.ok
  refine ⟨s,⟨_,m.v,two_binary M,m.ok,hs⟩,?_,?_⟩
  · intro a ha
    obtain ⟨i,b,hi,o⟩ := hm.1.1 _ ha
    obtain ⟨b',v⟩ := hs.total (show M.mem i m.v from
      tll (a:=⟨i,(omega M).closed (zf M) hk i hi⟩) (b:=n) hi (leP n (lo w)))
    have eq := (map_iff.mpr (graph_real y)).single (show Get (encode y) i b from ⟨a,o,sy a ha⟩)
      (get_iff.mpr (p _ (get_iff.mp v)))
    rw [op_iff.mp o,eq]
    exact get_iff.mp v
  · intro x hx sub
    obtain ⟨xb,miss⟩ := (missed_spec j x).mp hx
    rw [← encode_decode ((bits_spec _).mp xb)] at sub
    have ag := (sub_agrees (n:=m) hs p).mp sub
    exact miss ⟨w,g,fun i l => (ag i (tll l (leQ n _))).trans (q i l)⟩

theorem avoided (ha : Sub a (bits M))
    (h : IU882.Comeager M (fun z => ¬ M.mem (encode z) a)) : MeagerIn a (bits M) M.omega := by
  obtain ⟨O,d,e⟩ := h
  have dense : Dense O := by
    intro j w
    obtain ⟨z,hz⟩ := IU821FO.realize w
    obtain ⟨y,ag,r⟩ := d j (lo w) z
    exact ⟨y,hz.transfer ag,r⟩
  let q := fun i => missed O (asN M i)
  have v : V (base M) q :=
    vcut (p:=fun i r => ¬ OpenAt O (asN M i) (decode M r)) (V.const _)
      (IU821FO.openD (RV.const O) (Num.norm (V.root M)).up (vDecode (V.last _))).neg
  have gg := maps_graph (Y:=M.power (bits M)) v (fun i _ => (M.power_spec _ _).mpr
    (missed_nowhere dense (asN M i)).1) (X:=M.omega)
  refine ⟨ha,_,(map_iff.mpr gg).1,?_,?_⟩
  · intro i b hb
    obtain ⟨l,_,eq⟩ := (mem_graph _ v _).mp (get_iff.mp hb)
    obtain ⟨_,rfl⟩ := op_inj (M:=M) eq
    exact missed_nowhere dense _
  · intro x hx
    obtain ⟨z,rfl⟩ := binary_iff.mp ((bits_spec _).mp (ha _ hx))
    have hn : ¬ AllOpen O z := fun g => e z g hx
    obtain ⟨i,hi⟩ := not_forall.mp hn
    refine ⟨i.v,q i.v,get_iff.mpr ((mem_graph _ v _).mpr ⟨_,i.ok,rfl⟩),?_⟩
    unfold q
    change M.mem (encode z) (missed O (asN M i.v))
    rw [asN_v,missed_spec,decode_encode]
    exact ⟨bit_mem _,hi⟩

end IU891.Timed
