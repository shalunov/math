import IU8101PRectangle
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

def rowTest (M : Model.{u}) (i : N M) (U : M.obj) :=
  back M (IU882.C M) (fun z => slice M z i) U

theorem rowTest_spec (i : N M) (U z : M.obj) :
    M.mem z (rowTest M i U) ↔ M.mem z (IU882.C M) ∧ M.mem (slice M z i) U :=
  back_spec ((identity_stream M).slice_stream i).defn _ _ _

theorem vRowTest {i : Γ → N M} {U : Γ → M.obj} (d : Num A i) (e : V A U) :
    V A (fun t => rowTest M (i t) (U t)) := by
  apply vPart (V.const _)
  exact (sliceV (V.last _) d.up.up).mem e.up.up

theorem rowTest_native (i : N M) {U : M.obj} (u : Native M U) : Native M (rowTest M i U) :=
  stream_back ((identity_stream M).slice_stream i) (actualBorel_sigma M).2.1 u

theorem slice_lead {z : M.obj} (h : M.mem z (IU882.C M)) :
    slice M z 0 = lead M z := by
  obtain ⟨r,rfl⟩ := (IU882.C_spec _).mp h
  unfold lead
  rw [view_eq]
  apply M.ext
  intro x
  by_cases b : M.mem x M.omega
  · let i : N M := ⟨x,b⟩
    exact (slice_bit M r.v 0 i).trans (IU881.row_spec r 0 i).symm
  exact iff_of_false (fun e => b (slice_sub _ _ _ _ e)) (fun e => b ((IU881.row M r 0).sub x e))

theorem slice_drop {z : M.obj} (h : M.mem z (IU882.C M)) (i : N M) :
    slice M z (S i) = slice M (dropRow M z) i := by
  obtain ⟨r,rfl⟩ := (IU882.C_spec _).mp h
  unfold dropRow
  rw [view_eq]
  apply M.ext
  intro x
  by_cases b : M.mem x M.omega
  · let j : N M := ⟨x,b⟩
    rw [slice_bit M _ _ j,slice_bit M _ _ j,←IU821FO.bit_one,←IU821FO.bit_one,tailTape_paired]
  exact iff_of_false (fun e => b (slice_sub _ _ _ _ e)) (fun e => b (slice_sub _ _ _ _ e))

theorem row_first (U : M.obj) : rowTest M 0 U = tile M U (IU882.C M) := by
  apply M.ext
  intro z
  rw [rowTest_spec,tile_spec]
  exact and_congr_right fun h => by
    rw [slice_lead h,dropRow,and_iff_left ((IU882.C_spec _).mpr ⟨_,rfl⟩)]

theorem row_next (U : M.obj) (i : N M) :
    rowTest M (S i) U = tile M (IU882.C M) (rowTest M i U) := by
  apply M.ext
  intro z
  rw [rowTest_spec,tile_spec,rowTest_spec]
  exact and_congr_right fun h => by
    rw [slice_drop h,lead,dropRow,and_iff_right ((IU882.C_spec _).mpr ⟨_,rfl⟩),
      and_iff_right ((IU882.C_spec _).mpr ⟨_,rfl⟩)]

theorem vJoint {L : Γ → M.obj} (h : V A L) :
    V A (fun t => joint M (L t)) := by
  have e (l : M.obj) : joint M l =
      tab M (ActualBorel M) (fun W => OuterCandidate M (ProductClopen M l) W) := by
    have a := tab_spec (ActualBorel M) (vOuterCandidate (V.const (ProductClopen M l)) (V.root M))
    apply M.ext
    intro z
    rw [joint,actualMeasure_graph _ z,a.1 z]
    exact exists_congr fun E => and_congr_right fun b => by rw [a.2 E b]
  simp only [e]
  exact vTab (V.const _) (vOuterCandidate (vProductClopen h.up.up.up) (V.last _))

theorem marginal {L U : M.obj} (ad : AD M) (s : Rows M L) (u : Native M U) (i : N M) :
    read M (joint M L) (rowTest M i U) = read M (read M L i.v) U := by
  let P := fun k : N M => ∀ j : N M, read M (joint M (ShiftLawBank M L j)) (rowTest M k U) =
    read M (read M L (plus j k).v) U
  have d : D (base M) (fun z => P (asN M z)) := by
    apply D.allN
    have j := Num.norm (V.last (base M))
    have k := (Num.norm (V.root M)).up
    exact ((vJoint (vShiftLawBank L j)).rd (vRowTest k (V.const _))).eq
      (((V.const L).rd (j.add k).v).rd (V.const _))
  have t : Native M (IU882.C M) := (actualBorel_sigma M).2.1
  have z : P 0 := by
    intro j
    rw [row_first,tile_formula ad (s.shift j) u t,(((s.shift j).shift 1).law ad).2.2.1,
      shiftLawBank_read,cut_mul_one ((s.2 _).1.2 _ u)]
  have a (k : N M) (ih : P k) : P (S k) := by
    intro j
    rw [row_next,tile_formula ad (s.shift j) t (rowTest_native _ u),((s.shift j).2 0).2.2.1,
      shiftLawBank_step,ih,sp,ps,cutMul_comm (cutOne_mem M) ((s.2 _).1.2 _ u),
      cut_mul_one ((s.2 _).1.2 _ u)]
  have b := D.ind (r:=P) d z a i 0
  rwa [shiftLawBank_zero s.coded.row_maps,zp] at b

end IU8101.FO.Probability
