import IU4101ThreeSortPhysical
import IU4101MiddlePlacement
import IU4101TwoSortCoverage

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101BottomRecords IU4101TwoSortStage IU4101TwoSortCoverage IU4101RectangleRows
open IU4101FirstSuccessorRestriction IU4101FirstSuccessorRecords IU4101DualSuccessorPlacement
open IU4101LookupPoolAlignment IU4101ThirdRecords IU4101ThirdTopPlacement IU4101MiddlePlacement
open IU4101ThreeSortPhysical Classical
open IU4101FirstSuccessorPlacement (lowerRecord blankCode)
noncomputable section
namespace IU4101ThreeSortRectangle
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 6000000
set_option maxRecDepth 9800
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

structure Matches3 (p z i j x Y Z W : M.obj) (r s width : N M) (table : Real M)
    (L U T : N M) : Prop where
  base : Matches p z i x Y Z r width table L U
  top_diff : Distinct (packed2 z i j x) T
  top_valid : ∀ k : N M, k < lo T → Valid2 z i j x (look T k)
  top_edge : ∀ a b : N M, a < lo T → b < lo U →
    bit table (edgeIndex2 z i j x s (look U b) (look T a)) = requestBit W a b

theorem matches3_code {p z i j x Y Z W : Γ → M.obj} {r s width L U T : Γ → N M}
    {table : Γ → Real M} (dp : V A p) (dz : V A z) (di : V A i) (dj : V A j) (dx : V A x)
    (dY : V A Y) (dZ : V A Z) (dW : V A W) (dr : Num A r) (ds : Num A s) (dw : Num A width)
    (dt : RV A table) (dL : Num A L) (dU : Num A U) (dT : Num A T) :
    IU823FO.D A (fun a => Matches3 (p a) (z a) (i a) (j a) (x a) (Y a) (Z a) (W a)
      (r a) (s a) (width a) (table a) (L a) (U a) (T a)) := by
  have old := matches_code dp dz di dx dY dZ dr dw dt dL dU
  have diff : IU823FO.D A (fun x₀ => Distinct (packed2 (z x₀) (i x₀) (j x₀) (x x₀)) (T x₀)) := by
    apply IU823FO.D.allN
    apply IU823FO.D.allN
    let a := (Num.norm (V.last A)).up
    let b := Num.norm (V.last A.up)
    let va := packed2_code dz.up.up di.up.up dj.up.up dx.up.up (dT.up.up.look a)
    let vb := packed2_code dz.up.up di.up.up dj.up.up dx.up.up (dT.up.up.look b)
    exact (a.lt dT.up.up.lo).imp ((b.lt dT.up.up.lo).imp ((a.eq b).neg.imp (va.eq vb).neg))
  have valid : IU823FO.D A (fun x₀ => ∀ a : N M, a < lo (T x₀) → Valid2 (z x₀) (i x₀) (j x₀)
      (x x₀) (look (T x₀) a)) := by
    apply IU823FO.D.allN
    let a := Num.norm (V.last A)
    exact (a.lt dT.up.lo).imp (valid2_code dz.up di.up dj.up dx.up (dT.up.look a))
  have edge : IU823FO.D A (fun x₀ => ∀ a b : N M, a < lo (T x₀) → b < lo (U x₀) →
      bit (table x₀) (edgeIndex2 (z x₀) (i x₀) (j x₀) (x x₀) (s x₀)
        (look (U x₀) b) (look (T x₀) a)) = requestBit (W x₀) a b) := by
    apply IU823FO.D.allN
    apply IU823FO.D.allN
    let a := (Num.norm (V.last A)).up
    let b := Num.norm (V.last A.up)
    let idx := edge_index2_code dz.up.up di.up.up dj.up.up dx.up.up ds.up.up
      (dU.up.up.look b) (dT.up.up.look a)
    exact (a.lt dT.up.up.lo).imp ((b.lt dU.up.up.lo).imp
      ((dt.up.up.bit.call idx).eq (request_bit_code dW.up.up a b)))
  exact (old.and (diff.and (valid.and edge))).congr (fun _ =>
    ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.base,h.top_diff,h.top_valid,h.top_edge⟩⟩)

theorem extend_bottom3 {p K z i j x Y Z W : M.obj} {r s width L U T : N M} {table : Real M}
    (raw : IU311Internal.Raw M p K) (arm : LowerArm table)
    (realY : M.mem (read M Y (lo L).v) (IU311Internal.Cantor M))
    (old : Matches3 (Aligned p) z i j x Y Z W r s width table L U T) :
    ∃ a : N M, lo (hi a) ≠ 0 ∧ Matches3 (Aligned p) z i j x Y Z W r s width table (snoc L a) U T := by
  obtain ⟨a,ne,h⟩ := extend_lower raw arm realY old.base
  exact ⟨a,ne,⟨h,old.top_diff,old.top_valid,old.top_edge⟩⟩

theorem extend_middle3 {p K z i j x Y Z W : M.obj} {r s width L U T : N M} {table : Real M}
    (raw : IU311Internal.Raw M p K) (lookup : UniformLookup table) (ranks : r ≠ s)
    (old : Matches3 p z i j x Y Z W r s width table L U T) :
    ∃ b : N M, Matches3 p z i j x Y Z W r s width table L (snoc U b) T := by
  let w₀ := upperDemand Z L (lo U)
  let w₂ := lowerDemand W T (lo U)
  have len₀ : lo w₀ = lo L := lo_tab _ _
  have len₂ : lo w₂ = lo T := lo_tab _ _
  have low (a b : N M) (ha : a < lo w₀) (hb : b < lo w₀) (ne : a ≠ b) :
      outputAt p z x (lowerRecord w₀ a) ≠ outputAt p z x (lowerRecord w₀ b) := by
    unfold lowerRecord w₀
    rw [upper_demand_read Z L _ (len₀ ▸ ha),upper_demand_read Z L _ (len₀ ▸ hb),lo_cp,lo_cp]
    exact old.base.lower_diff a b (len₀ ▸ ha) (len₀ ▸ hb) ne
  have high (a b : N M) (ha : a < lo w₂) (hb : b < lo w₂) (ne : a ≠ b) :
      packed2 z i j x (useUpper w₂ a) ≠ packed2 z i j x (useUpper w₂ b) := by
    unfold useUpper w₂
    rw [lower_demand_read W T _ (len₂ ▸ ha),lower_demand_read W T _ (len₂ ▸ hb),lo_cp,lo_cp]
    exact old.top_diff a b (len₂ ▸ ha) (len₂ ▸ hb) ne
  obtain ⟨n,m,_,mb,valid,h₀,h₂⟩ := actual_mixed_middle_extension z i j x raw table lookup r s
    w₀ w₂ 0 (LabelCap U) ranks low high
  let b := middleCandidate n m
  have bm : lo b = m := lo_cp _ _
  have fresh (a : N M) (ah : a < lo U) : packedRecord z i x (look U a) ≠ packedRecord z i x b := by
    intro eq
    exact (ne_of_lt (llt (label_bounded ah) mb)) (N.ext ((op_inj eq).1.trans (congrArg N.v bm)))
  refine ⟨b,⟨⟨old.base.lower_diff,distinct_snoc old.base.upper_diff fresh,?_,old.base.lower_near,?_⟩,
    old.top_diff,old.top_valid,?_⟩⟩
  · intro a ah
    rw [snoc_len] at ah
    rcases ltS.mp ah with rfl|ah
    · rw [snoc_read_last]
      exact valid
    · rw [snoc_read_old _ _ ah]
      exact old.base.upper_valid a ah
  · intro a k ah kh
    rw [snoc_len] at ah
    rcases ltS.mp ah with rfl|ah
    · rw [snoc_read_last]
      have e := h₀ k (len₀.symm ▸ kh)
      rwa [lowerRecord,upper_demand_read Z L _ kh,lo_cp,hi_cp,request_bit_bool] at e
    · rw [snoc_read_old _ _ ah]
      exact old.base.edge _ _ ah kh
  · intro a k ah kh
    rw [snoc_len] at kh
    rcases ltS.mp kh with rfl|kh
    · rw [snoc_read_last]
      have e := h₂ a (len₂.symm ▸ ah)
      rwa [useUpper,lower_demand_read W T _ ah,lo_cp,hi_cp,request_bit_bool] at e
    · rw [snoc_read_old _ _ kh]
      exact old.top_edge _ _ ah kh

theorem extend_top3 {p z i j x Y Z W : M.obj} {r s width L U T : N M} {table : Real M}
    (lookup : UniformLookup table) (old : Matches3 p z i j x Y Z W r s width table L U T) :
    ∃ a : N M, Matches3 p z i j x Y Z W r s width table L U (snoc T a) := by
  let w := upperDemand W U (lo T)
  have len : lo w = lo U := lo_tab _ _
  have sep (a b : N M) (ah : a < lo w) (bh : b < lo w) (ne : a ≠ b) :
      packedRecord z i x (oldRecord w a) ≠ packedRecord z i x (oldRecord w b) := by
    unfold oldRecord w
    rw [upper_demand_read W U _ (len ▸ ah),upper_demand_read W U _ (len ▸ bh),lo_cp,lo_cp]
    exact old.base.upper_diff a b (len ▸ ah) (len ▸ bh) ne
  obtain ⟨m,_,mb,valid,edge⟩ := actual_top_extension z i j x table lookup s w 0 (LabelCap T) sep
  let a := candidate (markerBank w) m
  have am : lo a = m := lo_cp _ _
  have fresh (k : N M) (kh : k < lo T) : packed2 z i j x (look T k) ≠ packed2 z i j x a := by
    intro eq
    exact (ne_of_lt (llt (label_bounded kh) mb)) (N.ext ((op_inj eq).1.trans (congrArg N.v am)))
  refine ⟨a,⟨old.base,distinct_snoc old.top_diff fresh,?_,?_⟩⟩
  · intro k kh
    rw [snoc_len] at kh
    rcases ltS.mp kh with rfl|kh
    · rw [snoc_read_last]
      exact valid
    · rw [snoc_read_old _ _ kh]
      exact old.top_valid k kh
  · intro k q kh qh
    rw [snoc_len] at kh
    rcases ltS.mp kh with rfl|kh
    · rw [snoc_read_last]
      have e := edge q (len.symm ▸ qh)
      rwa [oldRecord,upper_demand_read W U _ qh,lo_cp,hi_cp,request_bit_bool] at e
    · rw [snoc_read_old _ _ kh]
      exact old.top_edge _ _ kh qh

theorem no_initial_demands (p z i j x Y Z W : M.obj) (r s w : N M) (table : Real M) :
    Matches3 p z i j x Y Z W r s w table (blankCode M) (blankCode M) (blankCode M) := by
  have no (a : N M) (h : a < lo (blankCode M)) : False := lt0 a (by simpa [blankCode,lo_tab] using h)
  exact ⟨empty_matches p z i x Y Z r w table,fun a _ h => (no a h).elim,fun a h => (no a h).elim,
    fun a _ h => (no a h).elim⟩

/-- Actual internally finite three-sort rectangle extension on one
    immutable physical prototype and one common lookup. Can start
    from arbitrary legal old finite frontiers and reach any numerical
    bound in the model's own omega, with both signed adjacent matrices. -/
theorem fill_rectangle3 {p K z i j x Y Z W : M.obj} {r s width L U T : N M} {table : Real M}
    (raw : IU311Internal.Raw M p K) (lookup : UniformLookup table) (ranks : r ≠ s)
    (realY : ∀ a : N M, M.mem (read M Y a.v) (IU311Internal.Cantor M))
    (old : Matches3 (Aligned p) z i j x Y Z W r s width table L U T) (n : N M) :
    ∃ l u t : N M, Initial L l ∧ Initial U u ∧ Initial T t ∧
      n ≤ lo l ∧ n ≤ lo u ∧ n ≤ lo t ∧ Matches3 (Aligned p) z i j x Y Z W r s width table l u t := by
  have lower := place_bottom_with_lookup table lookup
  apply IU823FO.D.ind (r:=fun n => ∃ l u t : N M, Initial L l ∧ Initial U u ∧ Initial T t ∧
    n ≤ lo l ∧ n ≤ lo u ∧ n ≤ lo t ∧ Matches3 (Aligned p) z i j x Y Z W r s width table l u t) _ _ _ n
  · apply IU823FO.D.exN
    apply IU823FO.D.exN
    apply IU823FO.D.exN
    let n := (Num.norm (V.root M)).up.up.up
    let l := (Num.norm (V.last (base M))).up.up
    let u := (Num.norm (V.last (base M).up)).up
    let t := Num.norm (V.last (base M).up.up)
    exact (initial_code (Num.const L) l).and ((initial_code (Num.const U) u).and
      ((initial_code (Num.const T) t).and ((n.le l.lo).and ((n.le u.lo).and ((n.le t.lo).and
        (matches3_code (V.const (Aligned p)) (V.const z) (V.const i) (V.const j) (V.const x)
          (V.const Y) (V.const Z) (V.const W) (Num.const r) (Num.const s) (Num.const width)
          (RV.const table) l u t))))))
  · exact ⟨L,U,T,initial_refl _,initial_refl _,initial_refl _,zle _,zle _,zle _,old⟩
  · rintro n ⟨l,u,t,il,iu,it,nl,nu,nt,st⟩
    obtain ⟨a,_,a₀⟩ := extend_bottom3 raw lower (realY (lo l)) st
    obtain ⟨b,b₁⟩ := extend_middle3 (aligned_raw raw).1 lookup ranks a₀
    obtain ⟨c,c₂⟩ := extend_top3 lookup b₁
    exact ⟨snoc l a,snoc u b,snoc t c,initial_trans il (initial_snoc _ _),initial_trans iu (initial_snoc _ _),
      initial_trans it (initial_snoc _ _),snoc_len l a ▸ monoS nl,snoc_len u b ▸ monoS nu,
      snoc_len t c ▸ monoS nt,c₂⟩

end IU4101ThreeSortRectangle
