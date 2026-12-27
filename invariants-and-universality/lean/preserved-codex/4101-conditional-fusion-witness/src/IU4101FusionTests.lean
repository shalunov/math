import IU4101CoreRequestSequence
import IU4101ClosedShapeCode

open IU4101SelectedTail IU4101DemandCoordinates IU4101OrdinalAlphabet IU4101RawCoordinates
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101ClosedShapeCode
open IU4101MatchingCertificate IU4101TypedGuardTests IU4101SignedBasis IU4101FiniteBasis
open IU4101CoreRequestSequence IU4101ActualRankQueries IU4101NumericBorel IU4102.Native Classical
noncomputable section
namespace IU4101Fusion
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 32000000
set_option maxRecDepth 13000

theorem pin_code (P : RawPlan M) {w : Γ → N M} {i k l : Γ → M.obj}
    (dw : Num A w) (di : V A i) (dk : V A k) (dl : V A l) :
    D A (fun t => Pinned P (w t) (i t) (k t) (l t)) := by
  apply D.and (di.mem (V.const P.a))
  apply D.exN
  apply D.exN
  let p := (Num.norm (V.last A)).up
  let q := Num.norm (V.last A.up)
  let r := rank_index_code P di.up.up
  exact (p.v.eq dk.up.up).and ((q.v.eq dl.up.up).and (meets_code dw.up.up (r.cp p) (r.cp q)))

theorem prefix_code {p n h : Γ → M.obj} (dp : V A p) (dn : V A n) (dh : V A h) :
    D A (fun t => PhysicalPrefix M.omega (p t) (n t) (h t)) := by
  let s : Nat → Γ → M.obj := fun j => match j with
    | 0 => fun _ => M.omega
    | 1 => p
    | 2 => n
    | _ => h
  have e (j : Nat) : V A (s j) := by
    rcases j with _|_|_|j <;> first | assumption | exact V.const _
  exact (of_formula (physicalPrefixF 0 1 2 3) e).congr
    (fun x => physicalPrefixS (fun j => s j x) 0 1 2 3)

theorem loc_code (L W : M.obj) {i p n r c : Γ → M.obj}
    (di : V A i) (dp : V A p) (dn : V A n) (dr : V A r) (dc : V A c) :
    D A (fun t => PhysicalLocation M.omega L W (i t) (p t) (n t) (r t) (c t)) := by
  apply D.ex
  apply D.ex
  let h := (V.last A).up
  let b := V.last A.up
  exact (rel_code' (V.const L) di.up.up dn.up.up dr.up.up).and
    ((prefix_code dp.up.up dn.up.up h).and
      ((val_code' (V.const W) dr.up.up b).and (val_code' b h dc.up.up)))

theorem coord_cases (P : RawPlan M) (L W x : M.obj) (w : N M) (i l n m : M.obj) (b : Bool) :
    CoordinateProof P L W x w i l n m b ↔
      (IU4102.void i ∧ ∃ k, Pinned P w i k l ∧ (RawTest x i k n m ↔ b = true)) ∨
      (∃ j k v, IU4102.succ j i ∧ Pinned P w i k l ∧ Pinned P w j v n ∧
        (RawTest x i k v m ↔ b = true)) ∨
      (IU4102.lim i ∧ M.mem n M.omega ∧ ∃ k p r c d t, Pinned P w i k l ∧
        IU4102.rel x i k p ∧ PhysicalLocation M.omega L W i p n r c ∧ Pinned P w r c d ∧
        IU4102.rel W r t d ∧ (IU4102.val t n m ↔ b = true)) := by
  constructor
  · intro h
    cases h with
    | bottom v a f => exact .inl ⟨v,_,a,f⟩
    | edge s a q f => exact .inr (.inl ⟨_,_,_,s,a,q,f⟩)
    | path u o a p h q t f => exact .inr (.inr ⟨u,o,_,_,_,_,_,_,a,p,h,q,t,f⟩)
  · rintro (⟨u,_,a,h⟩|⟨_,_,_,s,a,q,f⟩|⟨u,o,_,_,_,_,_,_,a,p,h,q,t,f⟩)
    · exact .bottom u a h
    · exact .edge s a q f
    · exact .path u o a p h q t f

theorem bool_code (b : Bool) : D A (fun _ => b = true) := by
  cases b
  · exact (D.no A).congr (fun _ => by simp)
  · exact (D.no A).neg.congr (fun _ => by simp)

theorem coord_code (P : RawPlan M) (L W : M.obj) (b : Bool)
    {w : Γ → N M} {x i l n m : Γ → M.obj} (dx : V A x) (dw : Num A w)
    (di : V A i) (dl : V A l) (dn : V A n) (dm : V A m) :
    D A (fun t => CoordinateProof P L W (x t) (w t) (i t) (l t) (n t) (m t) b) := by
  refine D.congr ?_ (fun t => (coord_cases P L W (x t) (w t) (i t) (l t) (n t) (m t) b).symm)
  apply D.or
  · apply D.and (zero_code di)
    apply D.ex
    let k := V.last A
    exact (pin_code P dw.up di.up k dl.up).and
      ((raw_test_code dx.up di.up k dn.up dm.up).iff (bool_code b))
  apply D.or
  · apply D.ex
    apply D.ex
    apply D.ex
    let j := (V.last A).up.up
    let k := (V.last A.up).up
    let v := V.last A.up.up
    exact (IU4101ActualRankQueries.succ_code j di.up.up.up).and
      ((pin_code P dw.up.up.up di.up.up.up k dl.up.up.up).and
      ((pin_code P dw.up.up.up j v dn.up.up.up).and
      ((raw_test_code dx.up.up.up di.up.up.up k v dm.up.up.up).iff (bool_code b))))
  apply D.and (limit_code di)
  apply D.and (dn.mem (V.const M.omega))
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  let k := (V.last A).up.up.up.up.up
  let p := (V.last A.up).up.up.up.up
  let r := (V.last A.up.up).up.up.up
  let c := (V.last A.up.up.up).up.up
  let d := (V.last A.up.up.up.up).up
  let t := V.last A.up.up.up.up.up
  let a := di.up.up.up.up.up.up
  let v := dw.up.up.up.up.up.up
  let o := dn.up.up.up.up.up.up
  exact (pin_code P v a k dl.up.up.up.up.up.up).and
    ((rel_code' dx.up.up.up.up.up.up a k p).and
    ((loc_code L W a p o r c).and ((pin_code P v r c d).and
    ((rel_code' (V.const W) r t d).and ((val_code' t o dm.up.up.up.up.up.up).iff (bool_code b))))))

theorem pinned_code (P : RawPlan M) (L W : M.obj) (b : Bool)
    {w j : Γ → N M} {x : Γ → M.obj} (dx : V A x) (dw : Num A w) (dj : Num A j) :
    D A (fun t => PinnedTest P L W (x t) (w t) (j t) b) := by
  apply D.or
  · apply D.or
    · apply D.and (bool_code b)
      apply D.neg
      apply D.ex
      apply D.ex
      apply D.ex
      apply D.ex
      exact arbitrary_coord_code P dj.up.up.up.up (V.last A).up.up.up (V.last A.up).up.up
        (V.last A.up.up).up (V.last A.up.up.up)
    · apply D.ex
      apply D.ex
      apply D.ex
      apply D.ex
      let i := (V.last A).up.up.up
      let k := (V.last A.up).up.up
      let n := (V.last A.up.up).up
      let m := V.last A.up.up.up
      exact (arbitrary_coord_code P dj.up.up.up.up i k n m).and
        (coord_code P L W b dx.up.up.up.up dw.up.up.up.up i k n m)
  apply D.and ((bool_code b).neg.congr (fun _ => by cases b <;> simp))
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  let i := (V.last A).up.up.up
  let k := (V.last A.up).up.up
  let n := (V.last A.up.up).up
  let m := V.last A.up.up.up
  exact (arbitrary_coord_code P dj.up.up.up.up i k n m).and (usable_code P i k n m).neg

end IU4101Fusion
