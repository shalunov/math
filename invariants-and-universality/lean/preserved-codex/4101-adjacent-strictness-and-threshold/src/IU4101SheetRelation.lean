import IU4101CodedSheet
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace IU4101Sync
open IU16410 IU823FO IU4101Fusion IU4101ChartLift IU4101ADRecoding
open IU4101CodedForce IU4101CodedForce.Ground IU4101InternalCollapse IU4101InternalDiagonal IU4103

attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

theorem record_relation (h : Deck M) (H : IU4102.ZF M.obj) (A : M.obj) :
    ∃ R, ∀ S y, IU4102.val R S y ↔ IU4102.sub S A ∧ y ∈ A ∧ Records h S y := by
  obtain ⟨P,pow⟩ := H.2.2.2.2.2.1 A
  obtain ⟨Q,bound⟩ := pairBound H P A
  have d : D (base M) (fun z => ∃ S y, S ∈ P ∧ y ∈ A ∧ IU4102.pair z S y ∧ Records h S y) := by
    apply D.ex
    apply D.ex
    let t := (V.last (base M)).up
    let u := V.last (base M).up
    exact (t.mem (V.const P)).and ((u.mem (V.const A)).and
      ((((V.root M).up.up.eq (t.ord u)).congr (fun _ => (pair_iff _ _ _).symm)).and
        (records_code h t u)))
  obtain ⟨R,read⟩ := IU823FO.sep Q d
  refine ⟨R,fun S y => ⟨?_,?_⟩⟩
  · rintro ⟨z,zr,sy⟩
    obtain ⟨_,T,x,tp,xa,tx,k⟩ := (read z).mp zr
    obtain ⟨rfl,rfl⟩ := pairInj sy tx
    exact ⟨(pow S).mp tp,xa,k⟩
  · rintro ⟨sa,ya,k⟩
    obtain ⟨z,sy⟩ := pairExists H S y
    have sp := (pow S).mpr sa
    exact ⟨z,(read z).mpr ⟨bound S y z sp ya sy,S,y,sp,ya,sy,k⟩,sy⟩

theorem no_records (h : Deck M) (H : IU4102.ZF M.obj) {A : M.obj} (two : Distinct A)
    (reach : ∀ S, Live A S → ∃ y, y ∈ A ∧ Records h S y)
    (separate : ∀ S T y, Live A S → Live A T → Records h S y → Records h T y → S = T) :
    False := by
  obtain ⟨R,r⟩ := record_relation h H A
  refine no_live_relation (R := R) H two ?_ ?_
  · intro S live
    obtain ⟨y,ya,k⟩ := reach S live
    exact ⟨y,ya,(r S y).mpr ⟨live.1,ya,k⟩⟩
  · intro S T y s t u v
    exact separate S T y s t ((r S y).mp u).2.2 ((r T y).mp v).2.2

theorem same_collapse (H : IU4102.ZF M.obj) {w I L B Slots A d T P G T' P' G' : M.obj}
    (sys : System w I L B Slots A d T P G)
    (cc : CutCollapse w A Slots d B T' P' G') : System w I L B Slots A d T' P' G' := by
  have tt (n x : M.obj) := (sys.collapse.1 n x).trans (cc.1 n x).symm
  have e : P = P' := IU4103.ext H fun t => by
    rw [sys.collapse.2.1,cc.2.1]
    unfold TypedPartial
    simp only [tt]
  subst P'
  obtain ⟨f,fm,ft⟩ := sys.fill
  refine ⟨sys.rich,sys.slots,cc,⟨f,fm,fun n x h => (tt n x).mp (ft n x h)⟩,?_⟩
  intro i h C x ih ic xc p pp
  obtain ⟨q,qp,u,hit⟩ := sys.reach i h C x ih ic xc p pp
  exact ⟨q,qp,(cc.2.2 q p).mpr ((sys.collapse.2.2 q p).mp u),hit⟩

#print axioms no_records
end IU4101Sync
