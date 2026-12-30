import SharpActualEMCrossOps
import SharpActualEMCrossHistory
import SharpActualEMCrossPaddedRow
import SharpActualEMCrossRowName
import SharpActualEMCrossLevelFrame
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
set_option maxHeartbeats 45000000
variable {V : ZFCModel.{0}} {A U W X Z z x c a b t r N P : V.obj}
  {w : Nat → V.obj} {J : SharpTruthFrame V X A}

/-- Both carriers can have different assignment and truth stocks.
Only the code and the padded assignment must be common. -/
theorem SharpEMCrossHull.marked (h : SharpEMCrossHull V U W N)
    (p : V.Product V.omega V.omega P)
    (stock : sharpEMPaddedCodes V P (w 0)) (g : SharpEMGrammarAt V A w r)
    (du : SharpEMNameDomain V A w U) (dw : SharpEMNameDomain V A w W)
    (pu : sharpClassSat V.mem (fun z => V.mem z U) w sharpEMCondensationProbe)
    (pw : sharpClassSat V.mem (fun z => V.mem z W) w sharpEMCondensationProbe)
    (an : V.mem A N) {i K : V.obj} (oi : V.Ordinal i) (si : V.sub i N)
    (level : relativeLast V (sharpMarkedDefBase V A) i K) : V.sub K N := by
  obtain ⟨oh,_,cl,codes⟩ := sharp_actual_em_cross_ops h du dw an
  apply sharp_actual_em_cross_history oi level (oh _ V.laws.infinity.1.1)
  intro b X Z bi base next lit ne zx xn
  have ob := ord_mem oi bi
  have bn := si _ bi
  have bu := h.left _ bn
  have bw := h.right _ bn
  obtain ⟨Y,J,⟨F,hF,fy⟩,xu,yu,j,eu,su,_⟩ :=
    sharp_actual_em_cross_level_stocks g du pu ob bu base ne
  obtain ⟨Y',M,⟨D,hD,dy⟩,xw,yw,l,ew,sw,_⟩ :=
    sharp_actual_em_cross_level_stocks g dw pw ob bw base ne
  obtain ⟨B,hB,bz⟩ := next
  have os := sharp_em_succ_ordinal ob
  have zu : V.mem Z U := sharp_marked_histories_overlap os os hF hB _ _ _ fy bz ▸ yu
  have zw : V.mem Z W := sharp_marked_histories_overlap os os hD hB _ _ _ dy bz ▸ yw
  have nameX : V.mem X N := by
    have e : push A (push A (V.env A)) = V.env A := by
      funext n
      rcases n with _|_|n <;> rfl
    apply h.closed X b A A A xu xw bn an an an sharpEMCrossLevelFormula
    · rw [e]
      exact sharp_actual_em_cross_level p stock g du pu ob bu base
    · rw [e]
      exact sharp_actual_em_cross_level p stock g dw pw ob bw base
  have jc : J.C = w 0 := congrFun (j.params Z) 2
  have mc : M.C = w 0 := congrFun (l.params Z) 2
  intro x xz
  obtain ⟨c,a,cc,ah,ae,af,left,right⟩ := sharp_actual_em_cross_padded_row J M
    j.root l.root j.codes (mc.trans jc.symm) j.seed lit xz cl oh xn zx
    (fun a ha am => (j.full _).mpr ⟨h.left _ ha,am⟩)
    (fun a ha am => (l.full _).mpr ⟨h.right _ ha,am⟩)
  have ch := codes _ _ p stock c (jc ▸ cc)
  have iu := du.tr _ zu _ xz
  have iw := dw.tr _ zw _ xz
  exact h.closed x X c a A iu iw nameX ch ah an sharpEMCrossRowFormula
    (sharp_actual_em_cross_row_name p stock g du xu j eu su (h.left _ ch) ae left iu)
    (sharp_actual_em_cross_row_name p stock g dw xw l ew sw (h.right _ ch) af right iw)

end IU13B2.Dyadic.InternalTree.Loom
