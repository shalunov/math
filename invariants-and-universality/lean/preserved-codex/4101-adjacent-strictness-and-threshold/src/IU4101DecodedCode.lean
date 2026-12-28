import IU4101ActualPair
import IU4101UpperSupply
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4101CodedForce.Ground
open IU4102 IU4103 IU4103.Form IU4102.Native IU4101InternalCollapse
universe u
variable {V : Type u} [Membership V V]

def namesF (w a L P G T K A B X : Nat) : F :=
  both (rankFamF a X) (.all (.all (.imp (valF (X+2) 1 0)
    (.all (.all (.all (iffF (relF 3 2 1 0)
      (both (.mem 2 (A+5)) (both (rowF (B+5) 4 1) (both (.mem 0 (P+5))
        (ruleF (w+5) (L+5) (P+5) (G+5) (T+5) (K+5) 4 (X+5) 2 0 1)))))))))))

theorem namesS (s : Nat → V) (w a L P G T K A B X : Nat) :
    sat (namesF w a L P G T K A B X) s ↔
      Names (s w) (s a) (s L) (s P) (s G) (s T) (s K) (s A) (s B) (s X) := by
  simp only [namesF,Names,rankFamS,sat,andS,valS,iffS,relS,rowS,ruleS,push]

end IU4101CodedForce.Ground

namespace IU4101Sync
open IU16410 IU823FO IU4101Fusion IU4101RawPayload IU4101ADRecoding
open IU4101CodedForce IU4101CodedForce.Ground IU4101InternalCollapse IU4101RawCoordinates

attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000

theorem observation_variable (O : M.obj) {Z p : Γ → M.obj} {x b : Γ → N M}
    (dz : V A Z) (dx : Num A x) (db : Num A b) (dp : V A p) :
    D A (fun t => Observation O (Z t) (x t) (b t) (p t)) := by
  apply D.exN
  let k := Num.norm (V.last A)
  apply D.and (mark_code dx.up db.up k)
  let env := IU4102.push Z (IU4102.push (fun _ => O) (IU4102.push p (fun _ _ => M.omega)))
  have defn : ∀ n, V A (env n) := by
    intro n
    match n with
    | 0 => exact dz
    | 1 => exact V.const O
    | 2 => exact dp
    | _+3 => exact V.const M.omega
  let env' := IU4102.push (fun t => (asN M t.2).v)
    (fun n (t : Γ × M.obj) => env n t.1)
  have defn' : ∀ n, V A.up (env' n) := by
    intro n
    cases n with
    | zero => exact k.v
    | succ n => exact (defn n).up
  exact (of_formula (outputTruthF 4 2 1 0 3) defn').congr
    (fun t => outputTruthS (fun n => env' n t) 4 2 1 0 3)

theorem observations_variable (O : M.obj) {Z P : Γ → M.obj}
    (dp : V A P) (dz : V A Z) :
    V A (fun t => observations (P t) O (Z t)) := by
  apply graphSet_code (V.const M.omega)
  apply V.pick (r := fun (t : Γ × M.obj) S => ∀ z, M.mem z S ↔
    Seen (P t.1) O (Z t.1) (asN M t.2) z) (V.const M.empty)
  apply D.all
  apply D.iff ((V.last A.up.up).mem (V.last A.up).up)
  apply D.exN
  apply D.ex
  let b := Num.norm (V.last A.up.up.up).up
  let p := V.last A.up.up.up.up
  exact (p.mem dp.up.up.up.up.up).and
    (((V.last A.up.up).up.up.eq (b.v.ord p)).and
    (observation_variable O dz.up.up.up.up.up (Num.norm (V.last A)).up.up.up.up b p))

end IU4101Sync
