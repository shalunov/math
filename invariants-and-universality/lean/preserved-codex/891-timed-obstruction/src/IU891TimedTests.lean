import IU891TimedSelectors

/-! One model object lists all the tests from a coded selector table.
    The verification below is local at an arbitrary prefix. -/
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

open IU891.RandomSection
open IU821FO (Borel)
variable {Γ : Type u} {A : Ctx M Γ} {L Q : Γ → M.obj} {j : Γ → N M} {R U : Γ → Real M}
variable {G H F : M.obj} {C E : Real M} {i : N M}

open IU.SmallTests (ProductOf Fiber PowerOf)

theorem cross_product (a b : M.obj) : ProductOf (cross M a b) a b := by
  intro p
  exact (mem_cross _ _ p).trans (exists_congr fun x => exists_congr fun y =>
    and_congr Iff.rfl (and_congr Iff.rfl op_iff.symm))

theorem arrow_power (a b : M.obj) : PowerOf (arrows M a b) a b := by
  intro x
  rw [map_iff]
  exact ⟨fun h => ((mem_cut _ (p:=Maps M a b) (by unfold Maps; fo) x).mp h).2,
    Ordered.arrow_in⟩

def assigned (F x : M.obj) := decode M (read M F x)

def value (u : Real M) (F : M.obj) (i : N M) (p : M.obj) :=
  encode (point u (assigned F (first M p)) i (decode M (second M p)))

def test (H : M.obj) (u : Real M) (F : M.obj) (i : N M) :=
  graphOn M (cross M H (bits M)) (value u F i)

def bank (H : M.obj) (u : Real M) (F : M.obj) :=
  graphOn M M.omega (fun k => test H u F (asN M k))

theorem valueV (hi : Num A j) (hl : V A L) :
    V A (fun a => value u F (j a) (L a)) :=
  vEncode (pointV (RV.const _) (vDecode ((V.const _).rd (IU881.firstV hl))) hi
    (vDecode (IU881.secondV hl)))

theorem testV (hi : Num A j) : V A (fun a => test H u F (j a)) :=
  vgraph (p:=fun a => value u F (j a)) (V.const _) (valueV hi.up (V.last _))

theorem test_map (H : M.obj) (u : Real M) (F : M.obj) (i : N M) :
    MapTo (test H u F i) (cross M H (bits M)) (bits M) :=
  map_iff.mpr (maps_graph (valueV (Num.const i) (V.root M)) (fun _ _ => bit_mem _))

theorem bank_map (H : M.obj) (u : Real M) (F : M.obj) :
    MapTo (bank H u F) M.omega (arrows M (cross M H (bits M)) (bits M)) :=
  map_iff.mpr (maps_graph (testV (Num.norm (V.root M))) (fun _ _ =>
    Ordered.arrow_in (map_iff.mp (test_map _ _ _ _))))

theorem bank_entry (H : M.obj) (u : Real M) (F : M.obj) (i : N M) :
    Get (bank H u F) i.v (test H u F i) := by
  apply get_iff.mpr
  apply (mem_graph _ (testV (Num.norm (V.root M))) _).mpr
  exact ⟨_,i.ok,by rw [asN_v]⟩

theorem test_eval (hx : M.mem x H) (hy : M.mem y (bits M)) :
    HasBoth (test H u F i) x y r ↔
    r = encode (point u (assigned F x) i (decode M y)) := by
  have a : Get (test H u F i) (M.ordered x y) (encode (point u (assigned F x) i (decode M y))) := by
    apply get_iff.mpr
    apply (mem_graph _ (valueV (Num.const i) (V.root M)) _).mpr
    exact ⟨_,in_cross hx hy,by rw [value,fst_pair,snd_pair]⟩
  constructor
  · rintro ⟨p,k,h⟩
    rw [op_iff.mp k] at h
    exact (test_map _ _ _ _).single h a
  · rintro rfl
    exact ⟨_,ordered _ _,a⟩

theorem test_thin (hx : M.mem x H) (d : diffuse g) (h : goodCode g (assigned F x))
    (u : Real M) (i : N M) : Thin (test H u F i) x (bits M) M.omega := by
  intro r hr
  obtain ⟨w,rfl⟩ := binary_iff.mp ((bits_spec r).mp hr)
  obtain ⟨b,e⟩ := sep (bits M) (p:=fun y => point u (assigned F x) i (decode M y) = w)
    ((pointV (RV.const _) (RV.const _) (Num.const _) (vDecode (V.root M))).v.eq (RV.const w).v
      |>.congr (fun _ => ⟨Real.ext,congrArg Real.v⟩))
  refine ⟨b,?_,point_meager d h (fun _ k => ((e _).mp k).1)
    (fun _ k => ((e _).mp k).2)⟩
  intro y
  refine (e y).trans (and_congr_right fun hy => ?_)
  rw [test_eval hx hy]
  exact ⟨fun q => (congrArg encode q).symm,fun q => encode_inj q.symm⟩

theorem bank_hits (hx : M.mem x H) (h : goodCode g (assigned F x)) (u : Real M) :
    ∃ E : Real M, Dense E ∧ ∀ v : Real M, AllOpen E v →
      ∀ w : Real M, degree (join u w) = read M g (IU882.cls v) →
        ∃ i : N M, ∃ t, Get (bank H u F) i.v t ∧ HasBoth t x (encode v) (encode w) := by
  obtain ⟨_,E,l,e⟩ := h
  refine ⟨E,l,fun v hv w q => ?_⟩
  obtain ⟨i,k⟩ := captures e hv q
  exact ⟨i,_,bank_entry _ _ _ i,(test_eval hx (bit_mem v)).mpr
    (by rw [decode_encode,k])⟩

end IU891.Timed
