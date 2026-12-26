import IU892Rows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 350000
noncomputable section
namespace IU892Transfer
open IU.SmallTests
open IU823FO (N S val bit tape)
universe u
variable {X : Type u} [L.Structure X] {w b c x y s : X}
variable (Z : ZF X) (hw : Omega w)
local notation "B" => native Z hw

theorem zero_empty : EmptySet (0 : N B).v := Z.empty.choose_spec
theorem one_spec : One (1 : N B).v := ⟨_,zero_empty Z hw,canonicalSucc Z w _⟩

theorem uniq_one {o : X} (ho : One o) : o = (1 : N B).v := by
  obtain ⟨z,hz,h⟩ := ho
  rw [Z.uniqEmpty hz (zero_empty Z hw)] at h
  exact BM.succ_eq Z h (canonicalSucc Z w _)

theorem binary_cases (hb : Binary b) (x : X) :
    x ∈ₘ b ↔ x = (0 : N B).v ∨ x = (1 : N B).v := by
  obtain ⟨z,o,hz,ho,hb⟩ := hb
  have h := One.single (o:=o) ⟨z,hz,ho⟩ hz Z
  rw [hb x,h x,uniq_one Z hw (o:=o) ⟨z,hz,ho⟩,Z.uniqEmpty hz (zero_empty Z hw)]

abbrev bits (x : X) := tape (val B x)

include Z hw in
theorem binary_map (hb : Binary b) (hx : MapTo x w b) : MapTo x w w :=
  ⟨hx.1,fun _ _ e => Binary.subOmega Z hb hw _ (hx.range e)⟩

theorem bit_get (hb : Binary b) (hx : MapTo x w b) (i : N B) :
    Get x i.v (bit (bits Z hw x) i).v := by
  have e := graph_at Z hw (map_graph Z hw (binary_map Z hw hb hx)) i
  rw [bits,(IU823FO.fnVal B x).bit_tape]
  rcases (binary_cases Z hw hb _).mp (hx.range e) with h|h
  · have t : val B x i = 0 := IU823FO.N.ext h
    rw [t,IU823FO.b0]
    rwa [t] at e
  · have t : val B x i = 1 := IU823FO.N.ext h
    rw [t,IU823FO.b1]
    rwa [t] at e

theorem bits_image (hc : CantorSpace c w) {a : X} (ha : Sub a c) :
    ∃ T : X, (∀ t, t ∈ₘ T → Sub t w) ∧
      ∀ x, x ∈ₘ c → ((bits Z hw x).v ∈ₘ T ↔ x ∈ₘ a) := by
  obtain ⟨o,T,ho,hT,h⟩ := IU892IndicatorBridge.tape_image Z hc ha
  obtain ⟨b,hb,hc⟩ := hc
  refine ⟨T,hT,fun x hx => ?_⟩
  obtain ⟨t,e,u⟩ := h x hx
  have f := (hc _).mp hx
  have g := binary_map Z hw hb f
  let r : IU823FO.Real B := ⟨t,fun i hi => g.1.domain ((e i).mp hi)⟩
  have hr : bits Z hw x = r := by
    apply IU823FO.Real.by_mem
    intro i
    rw [← IU821FO.bit_one]
    change _ ↔ i.v ∈ₘ t
    rw [e,uniq_one Z hw ho]
    exact ⟨fun k => by rw [← k]; exact bit_get Z hw hb f i,
      fun k => IU823FO.N.ext (f.single (bit_get Z hw hb f i) k)⟩
  rw [hr]
  exact u

theorem sub_agree (hx : MapTo x w b) (hy : MapTo y w b) (hb : Binary b)
    (n : N B) (hs : MapTo s n.v b) (h : Sub s x) (k : Sub s y) :
    IU821FO.Agree (bits Z hw x) (bits Z hw y) n := by
  intro i hi
  obtain ⟨z,hz⟩ := hs.total (show i.v ∈ₘ n.v from hi)
  exact IU823FO.N.ext ((hx.single (bit_get Z hw hb hx i) (BM.sub_read h hz)).trans
    (hy.single (BM.sub_read k hz) (bit_get Z hw hb hy i)))

theorem open_row (hc : CantorSpace c w) (E : IU823FO.Real B) (j : N B)
    {a : X} (h : Region c (fun x => IU821FO.OpenAt E j (bits Z hw x)) a) :
    OpenIn a c w := by
  obtain ⟨b,hb,hc⟩ := hc
  refine ⟨fun x hx => ((h x).mp hx).1,fun x hx => ?_⟩
  obtain ⟨hxc,v,hv,hxv⟩ := (h x).mp hx
  have fx := (hc x).mp hxc
  obtain ⟨s,hs,hsub⟩ := BM.restrict_script Z fx (hw.closed Z (IU823FO.lo v).ok)
  refine ⟨s,⟨_,_,hb,(IU823FO.lo v).ok,hs⟩,hsub,fun y hy hsy =>
    (h y).mpr ⟨hy,v,hv,hxv.transfer (sub_agree Z hw fx ((hc y).mp hy) hb _ hs hsub hsy)⟩⟩

#print axioms bits_image
#print axioms open_row
end IU892Transfer
