import IU4101ThirdMerge
import IU4101ThreeSortPoint

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101BottomBoard IU4101ZeroPrefix IU4101SuccessorPrefix IU4101BottomRecords IU4101FirstSuccessorAlphabet
open IU4101FirstSuccessorRecords IU4101FirstSuccessorRestriction IU4101ThirdAlphabet IU4101ThirdRecords
open IU4101ThirdPrefixNames IU4101ThirdPrefixReadout IU4101TopExtensional IU4101ThirdMerge
open IU4101TwoSortPhysical IU4101TwoSortSeparation IU4101TwoSortSemantics IU4101ThreeSortPhysical
open IU4101DualSuccessorPlacement IU4101ThirdTopPlacement IU4101MiddlePlacement IU4102.Native Classical
noncomputable section
namespace IU4101ThirdSeparation
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 25000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem render3_read_lower {a z i j p x b : M.obj} {r s : N M} {t : Real M} {l m u : Fn M}
    {k : M.obj} (ka : M.mem k a) (ne : k ≠ j) :
    read M (render3 a z i j p x b r s t l m u) k = read M (render a z i p x b r t l m) k :=
  patch_read_other ka ne

theorem render3_upper_mem {P : RawPlan M} {z i j p x b : M.obj} {r s : N M} {t : Real M} {l m u : Fn M}
    (ja : M.mem j P.a) (hm : Inside m) (hu : Inside u) (a k : N M) :
    M.mem k.v (read M (read M (render3 P.a z i j p x b r s t l m u) j) a.v) ↔
      Edge2 z i j x s t (u a) (m k) := by
  unfold render3
  rw [patch_read_same ja]
  exact (mask_bank2_spec z i j x s t hm hu).2 a k

private theorem selected_range_of_equal_record {P : RawPlan M}
    {Y z i p K D U bd bu : M.obj} (r : N M) (table : Real M)
    {ld md lu mu : Fn M} (hl : Inside ld) (hm : Inside md) (gl : Inside lu) (gm : Inside mu)
    (raw : IU311Internal.Raw M p K)
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    (za : M.mem z P.a) (ia : M.mem i P.a) (zv : IU4102.void z) (si : IU4102.succ z i)
    (dx : M.mem D P.X) (ux : M.mem U P.X) (bD : M.mem bd P.X) (bU : M.mem bu P.X)
    (clD : LowerComplete p z D ld) (clU : LowerComplete p z U lu) (bot : SameRoster z D U)
    {a b : N M} (h : packedRecord z i D (md a) = packedRecord z i U (mu b)) :
    let y := render P.a z i p D bd r table ld md
    let v := render P.a z i p U bu r table lu mu
    ∀ k, SelectedRange z y (read M (read M y i) a.v) k ↔
      SelectedRange z v (read M (read M v i) b.v) k := by
  let y := render P.a z i p D bd r table ld md
  let v := render P.a z i p U bu r table lu mu
  have dy := render_actual (x:=D) r table hl hm raw za ia zv si bD
  have dv := render_actual (x:=U) r table gl gm raw za ia zv si bU
  have low := lower_record_sets_same raw hy za zv dx ux bot
  have same (c d : N M) (e : outputAt p z D (ld c) = outputAt p z U (lu d)) :
      read M (read M y z) c.v = read M (read M v z) d.v := by
    let yd := physical_zero_roster za zv dy.1
    let vd := physical_zero_roster za zv dv.1
    exact zero_encode_inj P.H hy (IU4103.typed yd (legal_read_old yd c.ok)).2
      (IU4103.typed vd (legal_read_old vd d.ok)).2
      (Real.ext ((dy.2.1 c).trans (e.trans (dv.2.1 d).symm)))
  have bits (c d : N M) (e : outputAt p z D (ld c) = outputAt p z U (lu d)) :
      M.mem c.v (read M (read M y i) a.v) ↔ M.mem d.v (read M (read M v i) b.v) := by
    refine (render_edge_mem r table hl hm ia a c).trans (Iff.trans ?_
      (render_edge_mem r table gl gm ia b d).symm)
    unfold Edge
    rw [edge_index_extensional raw r _ _ _ _ e h]
  change ∀ k, SelectedRange z y (read M (read M y i) a.v) k ↔
    SelectedRange z v (read M (read M v i) b.v) k
  intro k
  constructor
  · rintro ⟨c,mc,eq⟩
    obtain ⟨d,hh⟩ := (clU _).mpr ((low _).mp ((clD _).mp ⟨c,rfl⟩))
    exact ⟨d,(bits c d hh).mp mc,eq.trans (same c d hh)⟩
  · rintro ⟨d,md',eq⟩
    obtain ⟨c,hh⟩ := (clD _).mpr ((low _).mpr ((clU _).mp ⟨d,rfl⟩))
    exact ⟨c,(bits c d hh.symm).mpr md',eq.trans (same c d hh.symm).symm⟩

theorem first_rendered_value_iff {P : RawPlan M}
    {Y z i j p K D U bd bu : M.obj} (r s : N M) (table : Real M) (lookup : UniformLookup table)
    {ld md td lu mu tu : Fn M} (hl : Inside ld) (hm : Inside md) (ht : Inside td)
    (gl : Inside lu) (gm : Inside mu) (gt : Inside tu) (raw : IU311Internal.Raw M p K)
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j)
    (dx : M.mem D P.X) (ux : M.mem U P.X) (bD : M.mem bd P.X) (bU : M.mem bu P.X)
    (clD : LowerComplete p z D ld) (clU : LowerComplete p z U lu)
    (cmD : UpperComplete z i D md) (cmU : UpperComplete z i U mu)
    (bot : SameRoster z D U) (a b : N M) :
    let y := render3 P.a z i j p D bd r s table ld md td
    let v := render3 P.a z i j p U bu r s table lu mu tu
    FirstValue z i y a = FirstValue z i v b ↔ packedRecord z i D (md a) = packedRecord z i U (mu b) := by
  let y₀ := render P.a z i p D bd r table ld md
  let v₀ := render P.a z i p U bu r table lu mu
  let y := render3 P.a z i j p D bd r s table ld md td
  let v := render3 P.a z i j p U bu r s table lu mu tu
  have yX := (render3_actual (x:=D) r s table hl hm ht raw za ia ja zv si sj bD).1
  have vX := (render3_actual (x:=U) r s table gl gm gt raw za ia ja zv si sj bU).1
  have y₀X := (render_actual (x:=D) r table hl hm raw za ia zv si bD).1
  have v₀X := (render_actual (x:=U) r table gl gm raw za ia zv si bU).1
  have ij : i ≠ j := fun e => IU4101.irref P.H j (e ▸ (sj i).mpr (.inr rfl))
  have zj : z ≠ j := fun e => zv i (e.symm ▸ (sj i).mpr (.inr rfl))
  have dy : FirstValue z i y a = FirstValue z i y₀ a :=
    (same_lower_of_reads P hy za zv yX y₀X (render3_read_lower za zj) (render3_read_lower ia ij)).2 a
  have dv : FirstValue z i v b = FirstValue z i v₀ b :=
    (same_lower_of_reads P hy za zv vX v₀X (render3_read_lower za zj) (render3_read_lower ia ij)).2 b
  change FirstValue z i y a = FirstValue z i v b ↔ _
  rw [dy,dv]
  unfold FirstValue
  rw [selected_letter_set_exact hy za zv y₀X v₀X]
  refine ⟨fun h => Classical.byContradiction (fun ne => ?_),fun h => ?_⟩
  · exact complete_renders_separate_upper r (place_bottom_with_lookup table lookup)
      hl hm gl gm raw hy za ia zv si dx ux bD bU clD clU cmD cmU bot ne h
  · exact selected_range_of_equal_record r table hl hm gl gm raw hy za ia zv si dx ux bD bU clD clU bot h

/-- Middle test distinguishing two different actual upper semantic values.
    Both bit demands use a single shared table; no generic third-level
    extension property is assumed. -/
theorem distinguish_top {z i j D p K : M.obj} (raw : IU311Internal.Raw M p K)
    (table : Real M) (lookup : UniformLookup table) (r s : N M) (sectors : r ≠ s)
    {a b : N M} (neq : packed2 z i j D a ≠ packed2 z i j D b) :
    ∃ k : N M, Valid z i D k ∧ bit table (edgeIndex2 z i j D s k a) = 0 ∧
      bit table (edgeIndex2 z i j D s k b) = 1 := by
  let w := pairDemand a b
  have a0 : (0 : N M) < lo w := by rw [pair_demand_len]; exact IU823FO.trans (next _) (next _)
  have a1 : (1 : N M) < lo w := by rw [pair_demand_len]; exact next _
  obtain ⟨n,m,_,_,valid,_,h⟩ := actual_mixed_middle_extension z i j D raw table lookup r s 0 w 0 0 sectors
    (fun k _ kh _ _ => False.elim (lt0 k (lo_zero (M:=M) ▸ kh))) (by
    intro i k ih kh ne
    rw [pair_demand_len] at ih kh
    rcases two_cases ih with rfl|rfl <;> rcases two_cases kh with rfl|rfl
    · exact (ne rfl).elim
    · unfold useUpper
      rw [pair_demand_read a b ih,pair_demand_read a b kh]
      simpa [nz] using neq
    · unfold useUpper
      rw [pair_demand_read a b ih,pair_demand_read a b kh]
      simpa [nz,ne_comm] using neq
    · exact (ne rfl).elim)
  refine ⟨middleCandidate n m,valid,?_,?_⟩
  · have h' := h _ a0
    unfold useUpper at h'
    rw [pair_demand_read a b (by rw [←pair_demand_len]; exact a0)] at h'
    simpa [IU823FO.bool] using h'
  · have h' := h _ a1
    unfold useUpper at h'
    rw [pair_demand_read a b (by rw [←pair_demand_len]; exact a1)] at h'
    simpa [IU823FO.bool,nz] using h'

end IU4101ThirdSeparation
