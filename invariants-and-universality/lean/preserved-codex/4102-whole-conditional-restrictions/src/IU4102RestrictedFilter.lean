import IU4102Restricted

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i c c' p p' q q' : M.obj} {m n l r U V' : N M}

open IU4101TwoSortStage IU4101NumericBorel IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101RenderVectors Classical

/-- Filter the ordered list of retained positions a second time. -/
def refilter (Q : N M → Prop) (w : N M) :=
  positions (fun j => Q (look w j)) (lo w)

theorem refilter_code {Q : N M → Prop} (dq : TestCode Q) : MapCode (refilter Q) :=
  fun dw => pos_code dw.lo (dq (dw.up.look (Num.norm (V.last _))))

theorem refilter_read {Q : N M → Prop} (dq : TestCode Q) (w : N M) {j : N M}
    (hj : j < lo (refilter Q w)) : look (refilter Q w) j < lo w :=
  ((member_positions (p:=fun i => Q (look w i))
    (fun i => dq ((Num.const w).look i)) (lo w) _).mp ⟨j,hj,rfl⟩).1

theorem refilter_snoc {Q : N M → Prop} (dq : TestCode Q) (w b : N M) :
    refilter Q (snoc w b) = if Q b then snoc (refilter Q w) (lo w) else refilter Q w := by
  have code (w : N M) : TestCode (fun i => Q (look w i)) := fun i => dq ((Num.const w).look i)
  unfold refilter
  rw [snoc_len,pos_succ (code _),snoc_read_last,
    positions_congr_inside (code (snoc w b)) (code w) (lo w)
      (fun _ h' => by rw [snoc_read_old _ _ h'])]

theorem positions_sub {P Q : N M → Prop} (dp : TestCode P) (dq : TestCode Q)
    (sub : ∀ j, Q j → P j) (n : N M) :
    let u := positions P n
    let v := positions Q n
    lo v = lo (refilter Q u) ∧ ∀ j, j < lo v → look v j = look u (look (refilter Q u) j) := by
  let R (n : N M) := let u := positions P n; let v := positions Q n
    lo v = lo (refilter Q u) ∧ ∀ j, j < lo v → look v j = look u (look (refilter Q u) j)
  have dc : D (base M) (fun x => R (asN M x)) := by
    let i := Num.norm (V.root M)
    let u := positions_code dp i
    let v := positions_code dq i
    let f := refilter_code dq u
    let j := Num.norm (V.last (base M))
    exact (v.lo.eq f.lo).and (D.allN ((j.lt v.up.lo).imp
      ((v.up.look j).eq (u.up.look (f.up.look j)))))
  apply D.ind (r:=R) dc _ _ n
  · unfold R
    rw [pos_zero dp,pos_zero dq]
    have len : lo (emptyNum M) = 0 := lo_tab _ _
    have d : TestCode (fun i => Q (look (emptyNum M) i)) := fun i => dq ((Num.const _).look i)
    dsimp only
    rw [refilter,len,pos_zero d,len]
    exact ⟨rfl,fun j hj => (lt0 j hj).elim⟩
  intro b ih
  unfold R at *
  rw [pos_succ dp,pos_succ dq]
  by_cases pb : P b
  · rw [ite_eq_left pb]
    dsimp only
    rw [refilter_snoc dq]
    by_cases qb : Q b
    · rw [ite_eq_left qb,ite_eq_left qb,snoc_len,snoc_len,ih.1]
      refine ⟨rfl,?_⟩
      intro j hj
      rcases ltS.mp hj with last|old
      · rw [last,← ih.1,snoc_read_last,ih.1,snoc_read_last,snoc_read_last]
      rw [snoc_read_old _ _ (ih.1.symm ▸ old),snoc_read_old _ _ old,
        snoc_read_old _ _ (refilter_read dq _ old)]
      exact ih.2 _ (ih.1.symm ▸ old)
    rw [ite_eq_right qb,ite_eq_right qb]
    refine ⟨ih.1,fun j hj => ?_⟩
    rw [snoc_read_old _ _ (refilter_read dq _ (ih.1 ▸ hj))]
    exact ih.2 j hj
  rw [ite_eq_right pb,ite_eq_right (mt (sub b) pb)]
  exact ih

#print axioms positions_sub
end IU4102PreparedSplit
