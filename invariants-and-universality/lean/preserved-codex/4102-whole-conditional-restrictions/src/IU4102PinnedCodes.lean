import IU4102GluedClean
import IU4102CountableBoards
import IU4102OpenTypedCode
import IU4102PairSideCode
import IU4102NegativeVector
import IU4101RawCoordinates

open IU16410 IU823FO IU4101ADRecoding IU311Internal Classical
noncomputable section
namespace IU4102.Native
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] instRosterMem
set_option maxHeartbeats 11000000
set_option maxRecDepth 13000

/-- Transport the original language into the model's formula contexts. -/
theorem satCode (p : IU4102.F) {s : Nat → Γ → M.obj} (ds : ∀ n, V A (s n)) :
    IU823FO.D A (fun t => IU4102.sat p (fun n => s n t)) :=
  IU4101RawCoordinates.of_formula p ds

theorem satAtCode (p : IU4102.F) {s : Γ → Nat → M.obj} (ds : ∀ n, V A (fun t => s t n)) :
    IU823FO.D A (fun t => IU4102.sat p (s t)) :=
  satCode p (s := fun n t => s t n) ds

theorem satCons {x : Γ → M.obj} {s : Nat → Γ → M.obj}
    (dx : V A x) (ds : ∀ n, V A (s n)) :
    ∀ n, V A (IU4102.push x s n) := by
  intro n
  cases n with
  | zero => exact dx
  | succ n => exact ds n

theorem satLast {x : Γ → M.obj} (dx : V A x) : ∀ _ : Nat, V A x := fun _ => dx

theorem pairSideCode {w a L W k i j c p q e : Γ → M.obj}
    (dw : V A w) (da : V A a) (dL : V A L) (dW : V A W) (dk : V A k) (di : V A i)
      (dj : V A j) (dc : V A c) (dp : V A p) (dq : V A q) (de : V A e) (priv localOnly : Prop) :
    IU823FO.D A (fun γ => PairSide
      (w γ) (a γ) (L γ) (W γ) (k γ) (i γ) (j γ) (c γ) (p γ) (q γ) (e γ) priv localOnly) := by
  have ds := satCons dw <| satCons da <| satCons dL <| satCons dW <| satCons dk <| satCons di <|
      satCons dj <| satCons dc <| satCons dp <| satCons dq <| satLast de
  exact (satCode (pairSideF 0 1 2 3 4 5 6 7 8 9 10 priv localOnly) ds).congr
    (fun _ => pairSideS _ 0 1 2 3 4 5 6 7 8 9 10 priv localOnly)

theorem openTypedChartCode {w a I z o N X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁ : Γ → M.obj}
    (dw : V A w) (da : V A a) (dI : V A I) (dz : V A z) (do' : V A o) (dN : V A N)
      (dX : V A X) (dk : V A k) (di : V A i) (dj : V A j) (dc₀ : V A c₀) (dc₁ : V A c₁)
      (dp₀ : V A p₀) (dp₁ : V A p₁) (dq₀ : V A q₀) (dq₁ : V A q₁) (de₀ : V A e₀)
      (de₁ : V A e₁) (dV₀ : V A V₀) (dV₁ : V A V₁) :
    IU823FO.D A (fun γ => OpenTypedChart
      (w γ) (a γ) (I γ) (z γ) (o γ) (N γ) (X γ) (k γ) (i γ) (j γ) (c₀ γ) (c₁ γ) (p₀ γ) (p₁ γ)
      (q₀ γ) (q₁ γ) (e₀ γ) (e₁ γ) (V₀ γ) (V₁ γ)) := by
  have ds := satCons dw <| satCons da <| satCons dI <| satCons dz <| satCons do' <| satCons dN <|
      satCons dX <| satCons dk <| satCons di <| satCons dj <| satCons dc₀ <|
      satCons dc₁ <| satCons dp₀ <| satCons dp₁ <| satCons dq₀ <| satCons dq₁ <|
      satCons de₀ <| satCons de₁ <| satCons dV₀ <| satLast dV₁
  exact (satCode (openTypedChartF 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19) ds).congr
    (fun _ => openTypedChartS _ 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19)

theorem testsNegativeCode {w F₀ t J k p₀ p₁ D : Γ → M.obj}
    (dw : V A w) (dF₀ : V A F₀) (dt : V A t) (dJ : V A J) (dk : V A k) (dp₀ : V A p₀)
      (dp₁ : V A p₁) (dD : V A D) :
    IU823FO.D A (fun γ => TestsNegative
      (w γ) (F₀ γ) (t γ) (J γ) (k γ) (p₀ γ) (p₁ γ) (D γ)) := by
  have ds := satCons dw <| satCons dF₀ <| satCons dt <| satCons dJ <| satCons dk <| satCons dp₀ <|
      satCons dp₁ <| satLast dD
  exact (satCode (testsNegativeF 0 1 2 3 4 5 6 7) ds).congr
    (fun _ => testsNegativeS _ 0 1 2 3 4 5 6 7)

theorem sharedIndexCode {c₀ c₁ m n : Γ → M.obj}
    (dc₀ : V A c₀) (dc₁ : V A c₁) (dm : V A m) (dn : V A n) :
    IU823FO.D A (fun γ => SharedIndex
      (c₀ γ) (c₁ γ) (m γ) (n γ)) := by
  have ds := satCons dc₀ <| satCons dc₁ <| satCons dm <| satLast dn
  exact (satCode (sharedIndexF 0 1 2 3) ds).congr
    (fun _ => sharedIndexS _ 0 1 2 3)

theorem bottomCleanCode {z₀ P X : Γ → M.obj} (dz : V A z₀) (dp : V A P) (dx : V A X) :
    IU823FO.D A (fun γ => BottomClean (z₀ γ) (P γ) (X γ)) := by
  apply IU823FO.D.and (boardInjectsCode (V.const M.omega) (dx.rd dz))
  apply IU823FO.D.all
  let m := V.last A
  exact (m.mem (V.const M.omega)).imp (inPoolCode dp.up (FnV.rd ((dx.rd dz).up.rd m)).tape.v)

theorem cleanPairCode {z₀ k c₀ c₁ P X Y : Γ → M.obj}
    (dz : V A z₀) (dk : V A k) (dc₀ : V A c₀) (dc₁ : V A c₁)
    (dp : V A P) (dx : V A X) (dy : V A Y) :
    IU823FO.D A (fun γ => CleanPair (z₀ γ) (k γ) (c₀ γ) (c₁ γ) (P γ) (X γ) (Y γ)) := by
  apply IU823FO.D.and (bottomCleanCode dz dp dx)
  apply IU823FO.D.and (bottomCleanCode dz dp dy)
  apply IU823FO.D.all
  apply IU823FO.D.all
  let m := (V.last A).up
  let n := V.last A.up
  let empty := IU4101RawCoordinates.zero_code dk.up.up
  apply IU823FO.D.imp (m.mem (V.const M.omega))
  apply IU823FO.D.imp (n.mem (V.const M.omega))
  apply IU823FO.D.imp (((dx.rd dz).up.up.rd m).eq ((dy.rd dz).up.up.rd n))
  exact (empty.and (sharedIndexCode dc₀.up.up dc₁.up.up m n)).or (empty.neg.and (m.eq n))

#print axioms satCode
#print axioms satAtCode
#print axioms satCons
#print axioms satLast
#print axioms pairSideCode
#print axioms openTypedChartCode
#print axioms testsNegativeCode
#print axioms sharedIndexCode
#print axioms bottomCleanCode
#print axioms cleanPairCode

end IU4102.Native
