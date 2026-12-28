import IU4102PinnedBottom
import IU4102PinnedCodes

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU311Internal IU4101RawPayload
open IU4101BottomBoard IU4101ZeroPrefix Classical
noncomputable section
namespace IU4102.Native
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] instRosterMem
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {X Y B T x y f g p q z₀ d v j k i a w I z o e N₀ h c₀ c₁ p₀ p₁ e₀ e₁ q₀ q₁ V₀ V₁ : M.obj}
open IU4101ClosedShapeCode IU4101ActualRankQueries

theorem pinnedRowsCode {u v z b : Γ → M.obj} (du : V A u) (dv : V A v) (dz : V A z) (db : V A b) :
    IU823FO.D A (fun t => ∀ m x, M.mem m (b t) →
      (IU4102.rel (u t) (z t) m x ↔ IU4102.rel (v t) (z t) m x)) := by
  apply IU823FO.D.all
  apply IU823FO.D.all
  let m := (V.last A).up
  let x := V.last A.up
  exact (m.mem db.up.up).imp ((rel_code' du.up.up dz.up.up m x).iff
    (rel_code' dv.up.up dz.up.up m x))

theorem pinnedBottomCode {z₀ k c₀ c₁ P V₀ V₁ D : Γ → M.obj}
    (dz : V A z₀) (dk : V A k) (dc : V A c₀) (dc' : V A c₁) (dp : V A P)
    (du : V A V₀) (dv : V A V₁) (dd : V A D) :
    IU823FO.D A (fun t => PinnedBottom (z₀ t) (k t) (c₀ t) (c₁ t) (P t) (V₀ t) (V₁ t) (D t)) := by
  unfold PinnedBottom
  apply IU823FO.D.all
  apply IU823FO.D.all
  apply IU823FO.D.all
  let s := (V.last A).up.up
  let x := (V.last A.up).up
  let y := V.last A.up.up
  apply IU823FO.D.imp (val_code' du.up.up.up s x)
  apply IU823FO.D.imp (val_code' dv.up.up.up s y)
  apply IU823FO.D.imp (cleanPairCode dz.up.up.up dk.up.up.up dc.up.up.up dc'.up.up.up dp.up.up.up x y)
  apply IU823FO.D.all
  apply IU823FO.D.all
  apply IU823FO.D.all
  let l := (V.last A.up.up.up).up.up
  let b := (V.last A.up.up.up.up).up
  let n := V.last A.up.up.up.up.up
  apply IU823FO.D.imp (l.mem (V.const M.omega))
  apply IU823FO.D.imp (b.mem (V.const M.omega))
  apply IU823FO.D.imp (n.mem (V.const M.omega))
  apply IU823FO.D.ex
  apply IU823FO.D.ex
  apply IU823FO.D.ex
  let r := (V.last A.up.up.up.up.up.up).up.up
  let x' := (V.last A.up.up.up.up.up.up.up).up
  let y' := V.last A.up.up.up.up.up.up.up.up
  have d₀ := satCons s.up.up.up.up.up.up <| satCons r <| satLast l.up.up.up
  apply IU823FO.D.and ((satCode (internalSameWordF 0 1 2) d₀).congr (fun _ => internalSameWordS _ 0 1 2))
  have d₁ := satCons dd.up.up.up.up.up.up.up.up.up <| satCons n.up.up.up <| satLast r
  apply IU823FO.D.and ((satCode (IU4103.rowF 0 1 2) d₁).congr (fun _ => IU4103.rowS _ 0 1 2))
  apply IU823FO.D.and (val_code' du.up.up.up.up.up.up.up.up.up r x')
  apply IU823FO.D.and (val_code' dv.up.up.up.up.up.up.up.up.up r y')
  let zz := dz.up.up.up.up.up.up.up.up.up
  exact (pinnedRowsCode x.up.up.up.up.up.up x' zz b.up.up.up).and
    (pinnedRowsCode y.up.up.up.up.up.up y' zz b.up.up.up)

#print axioms pinnedRowsCode
#print axioms pinnedBottomCode
end IU4102.Native
