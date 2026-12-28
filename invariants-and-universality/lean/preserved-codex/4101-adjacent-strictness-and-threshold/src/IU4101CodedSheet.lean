import IU4101DecodedCode
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace IU4101Sync
open IU16410 IU823FO IU4101Fusion IU4101RawPayload IU4101ADRecoding
open IU4101CodedForce IU4101CodedForce.Ground IU4101InternalCollapse IU4101RawCoordinates
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

/-- Constants fixed throughout the nonempty power set. -/
structure Deck (M : Model.{u}) where
  a : M.obj
  c : M.obj
  I : M.obj
  L : M.obj
  W : M.obj
  Banks : M.obj
  U : M.obj
  d : M.obj
  Slots : M.obj
  Y : M.obj
  O : M.obj
  E : M.obj
  N : M.obj
  Output : M.obj

variable (h : Deck M)

/-- A witness to a settled root value. No common choice of the witnesses
for different S is used in its definition. -/
def Records (S y : M.obj) : Prop :=
  ∃ B T P G R At J Z X C p : M.obj,
    CutBank h.c h.I h.Banks S B ∧
    CutCollapse M.omega h.U h.Slots h.d B T P G ∧
    Readout M.omega h.a h.I h.L h.W B h.Slots P G h.Y h.O h.E h.N R At J Z ∧
    Names M.omega h.a h.L P G (observations P h.Output Z) (addresses M)
      M.omega h.Banks X ∧
    IU4102.val X h.c C ∧ IU4102.rel C (origin M).v y p

theorem codedCut_code (h : Deck M) {S B : Γ → M.obj}
    (dS : V A S)    (dB : V A B) :
    D A (fun t => CutBank h.c h.I h.Banks (S t) (B t)) := by
  let env : Nat → Γ → M.obj :=
    IU4102.push (fun _ => h.c) (IU4102.push (fun _ => h.I) (IU4102.push (fun _ => h.Banks) (IU4102.push S (fun _ => B))))
  have en : ∀ n, V A (env n) := by
    intro n
    match n with
    | 0 => exact (V.const h.c)
    | 1 => exact (V.const h.I)
    | 2 => exact (V.const h.Banks)
    | 3 => exact dS
    | _+4 => exact dB
  exact (of_formula (cutBankF 0 1 2 3 4) en).congr
    (fun t => cutBankS (fun n => env n t) 0 1 2 3 4)


theorem codedCollapse_code (h : Deck M) {B T P G : Γ → M.obj}
    (dB : V A B)    (dT : V A T)    (dP : V A P)    (dG : V A G) :
    D A (fun t => CutCollapse M.omega h.U h.Slots h.d (B t) (T t) (P t) (G t)) := by
  let env : Nat → Γ → M.obj :=
    IU4102.push (fun _ => M.omega) (IU4102.push (fun _ => h.U) (IU4102.push (fun _ => h.Slots) (IU4102.push (fun _ => h.d) (IU4102.push B (IU4102.push T (IU4102.push P (fun _ => G)))))))
  have en : ∀ n, V A (env n) := by
    intro n
    match n with
    | 0 => exact (V.const M.omega)
    | 1 => exact (V.const h.U)
    | 2 => exact (V.const h.Slots)
    | 3 => exact (V.const h.d)
    | 4 => exact dB
    | 5 => exact dT
    | 6 => exact dP
    | _+7 => exact dG
  exact (of_formula (cutCollapseF 0 1 2 3 4 5 6 7) en).congr
    (fun t => cutCollapseS (fun n => env n t) 0 1 2 3 4 5 6 7)


theorem codedRead_code (h : Deck M) {B P G R At J Z : Γ → M.obj}
    (dB : V A B)    (dP : V A P)    (dG : V A G)    (dR : V A R)    (dAt : V A At)    (dJ : V A J)    (dZ : V A Z) :
    D A (fun t => Readout M.omega h.a h.I h.L h.W (B t) h.Slots (P t) (G t) h.Y h.O h.E h.N (R t) (At t) (J t) (Z t)) := by
  let env : Nat → Γ → M.obj :=
    IU4102.push (fun _ => M.omega) (IU4102.push (fun _ => h.a) (IU4102.push (fun _ => h.I) (IU4102.push (fun _ => h.L) (IU4102.push (fun _ => h.W) (IU4102.push B (IU4102.push (fun _ => h.Slots) (IU4102.push P (IU4102.push G (IU4102.push (fun _ => h.Y) (IU4102.push (fun _ => h.O) (IU4102.push (fun _ => h.E) (IU4102.push (fun _ => h.N) (IU4102.push R (IU4102.push At (IU4102.push J (fun _ => Z))))))))))))))))
  have en : ∀ n, V A (env n) := by
    intro n
    match n with
    | 0 => exact (V.const M.omega)
    | 1 => exact (V.const h.a)
    | 2 => exact (V.const h.I)
    | 3 => exact (V.const h.L)
    | 4 => exact (V.const h.W)
    | 5 => exact dB
    | 6 => exact (V.const h.Slots)
    | 7 => exact dP
    | 8 => exact dG
    | 9 => exact (V.const h.Y)
    | 10 => exact (V.const h.O)
    | 11 => exact (V.const h.E)
    | 12 => exact (V.const h.N)
    | 13 => exact dR
    | 14 => exact dAt
    | 15 => exact dJ
    | _+16 => exact dZ
  exact (of_formula (readoutF 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16) en).congr
    (fun t => readoutS (fun n => env n t) 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16)


theorem codedNames_code (h : Deck M) {P G T X : Γ → M.obj}
    (dP : V A P)    (dG : V A G)    (dT : V A T)    (dX : V A X) :
    D A (fun t => Names M.omega h.a h.L (P t) (G t) (T t) (addresses M) M.omega h.Banks (X t)) := by
  let env : Nat → Γ → M.obj :=
    IU4102.push (fun _ => M.omega) (IU4102.push (fun _ => h.a) (IU4102.push (fun _ => h.L) (IU4102.push P (IU4102.push G (IU4102.push T (IU4102.push (fun _ => (addresses M)) (IU4102.push (fun _ => M.omega) (IU4102.push (fun _ => h.Banks) (fun _ => X)))))))))
  have en : ∀ n, V A (env n) := by
    intro n
    match n with
    | 0 => exact (V.const M.omega)
    | 1 => exact (V.const h.a)
    | 2 => exact (V.const h.L)
    | 3 => exact dP
    | 4 => exact dG
    | 5 => exact dT
    | 6 => exact (V.const (addresses M))
    | 7 => exact (V.const M.omega)
    | 8 => exact (V.const h.Banks)
    | _+9 => exact dX
  exact (of_formula (namesF 0 1 2 3 4 5 6 7 8 9) en).congr
    (fun t => namesS (fun n => env n t) 0 1 2 3 4 5 6 7 8 9)


theorem records_code {S y : Γ → M.obj} (ds : V A S) (dy : V A y) :
    D A (fun t => Records h (S t) (y t)) := by
  unfold Records
  iterate 11 apply D.ex
  let b := (V.last A).up.up.up.up.up.up.up.up.up.up
  let t := (V.last A.up).up.up.up.up.up.up.up.up.up
  let p := (V.last A.up.up).up.up.up.up.up.up.up.up
  let g := (V.last A.up.up.up).up.up.up.up.up.up.up
  let r := (V.last A.up.up.up.up).up.up.up.up.up.up
  let at' := (V.last A.up.up.up.up.up).up.up.up.up.up
  let j := (V.last A.up.up.up.up.up.up).up.up.up.up
  let z := (V.last A.up.up.up.up.up.up.up).up.up.up
  let x := (V.last A.up.up.up.up.up.up.up.up).up.up
  let c := (V.last A.up.up.up.up.up.up.up.up.up).up
  let q := V.last A.up.up.up.up.up.up.up.up.up.up
  refine (codedCut_code h ds.up.up.up.up.up.up.up.up.up.up.up b).and ?_
  refine (codedCollapse_code h b t p g).and ?_
  refine (codedRead_code h b p g r at' j z).and ?_
  refine (codedNames_code h p g (observations_variable h.Output p z) x).and ?_
  refine (code_val x (V.const h.c) c).and ?_
  apply D.ex
  let u := V.last A.up.up.up.up.up.up.up.up.up.up.up
  exact (code_val c.up (V.const (origin M).v) u).and
    (code_val u dy.up.up.up.up.up.up.up.up.up.up.up.up q.up)

end IU4101Sync
