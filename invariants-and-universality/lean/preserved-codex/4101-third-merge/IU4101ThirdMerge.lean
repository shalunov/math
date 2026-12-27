import IU4101TopExtensional
import IU4101TwoSortSeparation

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101BottomBoard IU4101ZeroPrefix IU4101SuccessorPrefix IU4101BottomRecords IU4101FirstSuccessorAlphabet
open IU4101ThirdAlphabet IU4101ThirdRecords IU4101ThirdPrefixReadout IU4101ThirdPrefixNames
open IU4101TwoSortPhysical IU4101TwoSortSeparation IU4102.Native Classical
noncomputable section
namespace IU4101ThirdMerge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 14000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem first_values_of_alphabets {z i D U : M.obj}
    (h : ∀ e, Symbol z i D e ↔ Symbol z i U e) (a : M.obj) :
    (∃ k : N M, a = FirstValue z i D k) ↔ (∃ k : N M, a = FirstValue z i U k) := by
  have same (D : M.obj) :
      (∃ k : N M, a = FirstValue z i D k) ↔ Symbol z i D (actualSymbol a) := by
    rw [actual_exact]
    constructor
    · rintro ⟨k,eq⟩
      exact ⟨_,⟨k,rfl⟩,eq⟩
    · rintro ⟨T,⟨k,rfl⟩,eq⟩
      exact ⟨k,eq⟩
  exact (same D).trans ((h _).trans (same U).symm)

def Relocated2 (z i D U Tm : M.obj) :=
  IU311Internal.cut M M.omega (fun j => PicksFirst z i U Tm (FirstValue z i D (asN M j)))

theorem relocated2_code {z i D U Tm : Γ → M.obj} (dz : V A z) (di : V A i) (dd : V A D)
    (du : V A U) (dv : V A Tm) : V A (fun t => Relocated2 (z t) (i t) (D t) (U t) (Tm t)) :=
  IU311Internal.vCut (V.const _) (picks_first_code dz.up di.up du.up dv.up
    (first_value_code dz.up di.up dd.up (Num.norm (V.last A))))

theorem relocated2_read (z i D U Tm j : M.obj) :
    M.mem j (Relocated2 z i D U Tm) ↔ M.mem j M.omega ∧ PicksFirst z i U Tm (FirstValue z i D (asN M j)) :=
  IU311Internal.mem_cut _ (picks_first_code (V.const z) (V.const i) (V.const U) (V.const Tm)
    (first_value_code (V.const z) (V.const i) (V.const D) (Num.norm (V.root M)))) j

theorem relocated2_exact {z i D U Tm : M.obj} (h : ∀ e, Symbol z i D e ↔ Symbol z i U e) (a : M.obj) :
    PicksFirst z i D (Relocated2 z i D U Tm) a ↔ PicksFirst z i U Tm a := by
  constructor
  · rintro ⟨k,kv,rfl⟩
    exact (asN_v k) ▸ ((relocated2_read _ _ _ _ _ _).mp kv).2
  · intro h'
    obtain ⟨k,eq⟩ := (first_values_of_alphabets h a).mpr (let ⟨l,_,hl⟩ := h'; ⟨l,hl⟩)
    refine ⟨k,(relocated2_read _ _ _ _ _ _).mpr ⟨k.ok,?_⟩,eq⟩
    rw [asN_v,←eq]
    exact h'

def MergeRow2 (z i j D U : M.obj) (d : N M) :=
  if lo d = 0 then read M (read M D j) (hi d).v
  else Relocated2 z i D U (read M (read M U j) (hi d).v)

theorem merge_row2_code {z i j D U : Γ → M.obj} (dz : V A z) (di : V A i) (dj : V A j)
    (dd : V A D) (du : V A U) {d : Γ → N M} (dn : Num A d) :
    V A (fun t => MergeRow2 (z t) (i t) (j t) (D t) (U t) (d t)) :=
  V.ite (dn.lo.eq (Num.const 0)) ((dd.rd dj).rd dn.hi.v)
    (relocated2_code dz di dd du ((du.rd dj).rd dn.hi.v))

def MergeBank2 (z i j D U : M.obj) :=
  graphSet M.omega (fun k => MergeRow2 z i j D U (asN M k))

theorem merge_bank2_good {P : RawPlan M} {z i j D U : M.obj}
    (ja : M.mem j P.a) (sj : IU4102.succ i j) (dx : M.mem D P.X) :
    IU4102.graph (MergeBank2 z i j D U) (IU4102.el M.omega) (fun T => IU4102.sub T M.omega) ∧
      ∀ k : N M, IU4102.val (MergeBank2 z i j D U) k.v (MergeRow2 z i j D U k) := by
  have d := (P.raw _).mp dx
  let b := d.successor j i _ (legal_read_old d.family ja) sj
  have subset (k : M.obj) (_ : M.mem k M.omega) : IU4102.sub (MergeRow2 z i j D U (asN M k)) M.omega := by
    unfold MergeRow2
    split
    · exact (IU4103.typed b (legal_read_old b (hi (asN M k)).ok)).2
    · exact fun l h => ((relocated2_read _ _ _ _ _ _).mp h).1
  obtain ⟨g,eq⟩ := built_graph M.omega (P:=fun T => IU4102.sub T M.omega)
    (merge_row2_code (V.const z) (V.const i) (V.const j) (V.const D) (V.const U) (Num.norm (V.root M))) subset
  exact ⟨g,fun d => (eq _ _).mpr ⟨d.ok,by rw [asN_v]⟩⟩

def Merge2 (P : RawPlan M) (z i j D U : M.obj) :=
  patch P.a j D (MergeBank2 z i j D U)

theorem merge2_actual (P : RawPlan M) {z i j D U : M.obj}
    (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (zv : IU4102.void z) (sj : IU4102.succ i j) (dx : M.mem D P.X) :
    M.mem (Merge2 P z i j D U) P.X ∧ read M (Merge2 P z i j D U) z = read M D z ∧
      read M (Merge2 P z i j D U) i = read M D i ∧
      ∀ k : N M, read M (read M (Merge2 P z i j D U) j) k.v = MergeRow2 z i j D U k := by
  have b := merge_bank2_good (U:=U) (z:=z) ja sj dx
  have raw := (P.raw _).mp dx
  have a : i ≠ j := fun e => IU4101.irref P.H j (e ▸ (sj i).mpr (.inr rfl))
  have t : z ≠ j := fun e => zv i (e.symm ▸ (sj i).mpr (.inr rfl))
  refine ⟨(P.raw _).mpr (patch_successor_raw raw sj b.1),patch_read_other za t,patch_read_other ia a,fun k => ?_⟩
  unfold Merge2
  rw [patch_read_same ja,read_old b.1 (b.2 k)]

theorem same_lower_of_reads (P : RawPlan M) {Y z i D U : M.obj}
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    (za : M.mem z P.a) (zv : IU4102.void z) (dx : M.mem D P.X) (ux : M.mem U P.X)
    (hz : read M D z = read M U z) (hi : read M D i = read M U i) :
    (∀ e, Symbol z i D e ↔ Symbol z i U e) ∧ ∀ k : N M, FirstValue z i D k = FirstValue z i U k := by
  have same : SameRoster z D U := fun a => by unfold RosterRange; rw [hz]
  have mask (S : M.obj) : ActualMaskAt i D S ↔ ActualMaskAt i U S := by unfold ActualMaskAt; rw [hi]
  have eq (S : M.obj) : selectedLetterSet z D S = selectedLetterSet z U S :=
    (selected_letter_set_exact hy za zv dx ux).mpr (fun a => by unfold SelectedRange; rw [hz])
  have sym (e : M.obj) : Symbol z i D e ↔ Symbol z i U e := by
    refine ⟨symbol_mono_of_masks hy za zv dx ux same ?_ e,
      symbol_mono_of_masks hy za zv ux dx (fun x => (same x).symm) ?_ e⟩
    · exact fun S h => ⟨S,(mask S).mp h,fun a => by unfold SelectedRange; rw [hz]⟩
    · exact fun S h => ⟨S,(mask S).mpr h,fun a => by unfold SelectedRange; rw [hz]⟩
  refine ⟨sym,fun k => ?_⟩
  unfold FirstValue
  rw [hi]
  exact eq _

theorem record2_mono {z i j D U : M.obj} (h : ∀ e, Symbol2 z i j D e → Symbol2 z i j U e) :
    ∀ a, Record2 z i j D a → Record2 z i j U a := by
  have names (e : M.obj) (h' : Symbol z i D e) := marker2_exact.mp (h _ (marker2_exact.mpr h'))
  have tr (e : M.obj) : Triple2 z i j D e → Triple2 z i j U e := by
    rintro ⟨k,t,n,w,ks,⟨hd,hw⟩,rfl⟩
    exact ⟨k,t,n,w,names k ks,⟨hd,fun j jn => h _ (hw j jn)⟩,rfl⟩
  rintro x ⟨m,n,l,a,b,⟨ad,aw⟩,⟨bd,bw⟩,di,rfl⟩
  exact ⟨m,n,l,a,b,⟨ad,fun j u => h _ (aw j u)⟩,⟨bd,fun j u => tr _ (bw j u)⟩,di,rfl⟩

theorem symbol2_mono {z i j D U : M.obj}
    (lower : ∀ e, Symbol z i D e → Symbol z i U e)
    (top : ∀ V, ActualMaskAt j D V → ∃ W, ActualMaskAt j U W ∧ SelectedFirst z i D V = SelectedFirst z i U W) :
    ∀ e, Symbol2 z i j D e → Symbol2 z i j U e := by
  rintro e (rfl|⟨a,ha,rfl⟩|⟨V,hv,rfl⟩)
  · exact .inl rfl
  · exact marker2_exact.mpr (lower a ha)
  · exact actual2_exact.mpr (top V hv)

/-- Merge both genuine rank-two alphabets into one lawful original raw
    carrier, keeping rank zero and rank one of the left source exactly.
    Rank-two bits from the right are relocated along equal semantic
    rank-one values, not raw record numbers. -/
theorem merge2_includes (P : RawPlan M) {Y z i j D U : M.obj}
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (zv : IU4102.void z) (sj : IU4102.succ i j) (dx : M.mem D P.X) (_ux : M.mem U P.X)
    (low : ∀ e, Symbol z i D e ↔ Symbol z i U e) :
    let W := Merge2 P z i j D U
    M.mem W P.X ∧ (∀ e, Symbol z i D e ↔ Symbol z i W e) ∧ (∀ e, Symbol z i U e ↔ Symbol z i W e) ∧
      (∀ a, Record2 z i j D a → Record2 z i j W a) ∧ (∀ a, Record2 z i j U a → Record2 z i j W a) := by
  let W := Merge2 P z i j D U
  have m := merge2_actual P (U:=U) za ia ja zv sj dx
  have eq := same_lower_of_reads P hy za zv dx m.1 m.2.1.symm m.2.2.1.symm
  have left := eq.1
  have right (e : M.obj) := (low e).symm.trans (left e)
  have pull (T a : M.obj) : PicksFirst z i D T a ↔ PicksFirst z i W T a := by
    unfold PicksFirst
    exact exists_congr fun k => and_congr_right fun _ => by rw [eq.2 k]
  refine ⟨m.1,left,right,record2_mono (symbol2_mono (fun e => (left e).mp) ?_),
    record2_mono (symbol2_mono (fun e => (right e).mp) ?_)⟩
  · rintro T ⟨k,rfl⟩
    let l := cp 0 k
    have e : read M (read M W j) l.v = read M (read M D j) k.v := by rw [m.2.2.2 l]; simp [l,MergeRow2]
    refine ⟨_,⟨l,rfl⟩,?_⟩
    rw [e]
    exact M.ext _ _ fun a => (selected_first_read _ _ _ _ _).trans
      ((pull _ a).trans (selected_first_read _ _ _ _ _).symm)
  · rintro T ⟨k,rfl⟩
    let l := cp 1 k
    have e : read M (read M W j) l.v = Relocated2 z i D U (read M (read M U j) k.v) := by
      rw [m.2.2.2 l]
      simp [l,MergeRow2,nz]
    refine ⟨_,⟨l,rfl⟩,?_⟩
    rw [e]
    exact M.ext _ _ fun a => (selected_first_read _ _ _ _ _).trans
      ((relocated2_exact low a).symm.trans ((pull _ a).trans (selected_first_read _ _ _ _ _).symm))

end IU4101ThirdMerge
