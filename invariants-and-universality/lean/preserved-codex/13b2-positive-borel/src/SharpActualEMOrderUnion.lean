import SharpActualEMOrderState

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel

namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {n J F H Y U R : V.obj}

/-- A union is again an actual state. Reading its diagonal and
distinct edges commutes with union, including the empty union. -/
theorem sharp_actual_em_order_state_union
    (read : sharpEMOrderRead V Y U R)
    (earlier : ∀ j, V.mem j n → sharpEMOrderState V (V.app J j) (V.app F j) (V.app H j))
    (un : ∀ z, V.mem z Y ↔ ∃ j, V.mem j n ∧ V.mem z (V.app J j)) :
    sharpEMOrderState V Y U R ∧
      (∀ x, V.mem x U ↔ ∃ j, V.mem j n ∧ V.mem x (V.app F j)) ∧
      ∀ x y, V.atPair R x y ↔ ∃ j, V.mem j n ∧ V.mem x (V.app F j) ∧
        V.mem y (V.app F j) ∧ V.atPair (V.app H j) x y := by
  have diag (x : V.obj) : V.mem x U ↔ ∃ j, V.mem j n ∧ V.mem x (V.app F j) :=
    (read.1 x).trans ((un (V.ordered x x)).trans (exists_congr fun j => and_congr_right fun jn =>
      ((sharp_actual_em_order_state_read (earlier j jn)).1 x).symm))
  have incl (j : V.obj) (jn : V.mem j n) : V.sub (V.app F j) U :=
    fun x xj => (diag x).mpr ⟨j,jn,xj⟩
  have edge (x y : V.obj) : V.atPair R x y ↔ ∃ j, V.mem j n ∧ V.mem x (V.app F j) ∧
      V.mem y (V.app F j) ∧ V.atPair (V.app H j) x y := by
    constructor
    · intro xy
      obtain ⟨xu,yu⟩ := sharp_rel_bound read.2 _ _ xy
      obtain ⟨ne,yxy⟩ := (read.2.2 _ _ xu yu).mp xy
      obtain ⟨j,jn,jxy⟩ := (un (V.ordered x y)).mp yxy
      have h := earlier _ jn
      obtain ⟨xj,yj⟩ := sharp_rel_bound h.1 _ _ jxy
      exact ⟨j,jn,xj,yj,(h.2.2 _ _ xj yj).mpr ⟨ne,jxy⟩⟩
    · rintro ⟨j,jn,xj,yj,h⟩
      obtain ⟨ne,jxy⟩ := ((earlier _ jn).2.2 _ _ xj yj).mp h
      exact (read.2.2 _ _ (incl _ jn _ xj) (incl _ jn _ yj)).mpr
        ⟨ne,(un _).mpr ⟨j,jn,jxy⟩⟩
  refine ⟨⟨⟨?_,?_⟩,read.2⟩,diag,edge⟩
  · intro z zy
    obtain ⟨j,jn,zj⟩ := (un _).mp zy
    obtain ⟨x,y,xj,yj,e⟩ := (earlier j jn).1.1 _ zj
    exact ⟨x,y,incl _ jn _ xj,incl _ jn _ yj,e⟩
  · intro x y xu yu
    constructor
    · intro e
      by_cases eq : x = y
      · exact .inl eq
      · exact .inr ((read.2.2 _ _ xu yu).mpr ⟨eq,e⟩)
    · rintro (rfl|e)
      · exact (read.1 _).mp xu
      · exact ((read.2.2 _ _ xu yu).mp e).2

/-- Translate the literal limit rule of the relative history,
retaining the very same J, F and H and the same earlier indices. -/
theorem sharp_actual_em_order_limit_rule {Step : V.obj → V.obj → Prop} {I S : V.obj}
    (jm : V.Map J I S) (sub : V.sub n I)
    (read : sharpEMOrderRead V Y U R)
    (earlier : ∀ j, V.mem j n → sharpEMOrderState V (V.app J j) (V.app F j) (V.app H j))
    (rule : relativeHistoryRule V Step n J Y)
    (limit : ¬ ∃ j, V.mem j n ∧ n = V.succ j) :
    sharpEMOrderState V Y U R ∧
      (∀ x, V.mem x U ↔ ∃ j, V.mem j n ∧ V.mem x (V.app F j)) ∧
      ∀ x y, V.atPair R x y ↔ ∃ j, V.mem j n ∧ V.mem x (V.app F j) ∧
        V.mem y (V.app F j) ∧ V.atPair (V.app H j) x y := by
  apply sharp_actual_em_order_state_union read earlier
  intro z
  rw [rule.2 limit]
  constructor
  · rintro ⟨j,x,jn,jx,zx⟩
    exact ⟨j,jn,(map_at jm jx).symm ▸ zx⟩
  · rintro ⟨j,jn,h⟩
    exact ⟨j,_,jn,(jm.2 _ (sub _ jn)).2,h⟩

end IU13B2.Dyadic.InternalTree.Loom
