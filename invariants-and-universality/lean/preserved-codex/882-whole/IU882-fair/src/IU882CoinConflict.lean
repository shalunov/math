import IU882CoinInvariant
open IU823FO IU16410 IU882 IU821FO Classical
noncomputable section
namespace IU882.Coin
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5500000
set_option maxRecDepth 7000
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M} {r t : Γ → Real M}
variable {P T : Real M → Prop} {B x y z : Real M} {j k m n w : N M}
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
local infixl:70 " *ₘ " => times
variable {μ : M.obj}

open IU862.Native
def pairedTest (M : Model.{u}) (H : M.obj) (z : Real M) :=
  M.atPair H (cls (evenPart z)) (cls (oddPart z))
theorem paired_region (H : M.obj) : Region M (pairedTest M H) := fun a =>
  ((vCls (Baire.dEven a)).ord (vCls (Baire.dOdd a))).mem (V.const _)
theorem paired_stable (H : M.obj) : Stable (pairedTest M H) := by
  intro x y e
  have h := (interleave_iff (evenPart x) (oddPart x) (evenPart y) (oddPart y)).mp
    (by rw [interleave_split,interleave_split]; exact e)
  unfold pairedTest
  rw [(cls_eq _ _).mpr h.1,(cls_eq _ _).mpr h.2]
  exact id
theorem paired_join (H : M.obj) (x y : Real M) :
    pairedTest M H (join x y) ↔ M.atPair H (cls x) (cls y) := by
  rw [pairedTest,(Baire.parts x y).1,(Baire.parts x y).2]


/-- Definability of a completed fair assertion on sections uses only
model quantifiers over the raw cover codes. -/
theorem dRows (H : M.obj) : Region M (fun x =>
    Conull M (fun y => M.atPair H (cls x) (cls y))) := by
  intro Γ A r t
  apply D.congr _ (fun x => (conull _).symm)
  apply D.allN; apply D.exR
  let k := Num.norm (V.last A)
  let U := RV.view (V.last A.up)
  apply D.and (boundD U k.up)
  apply D.allR
  let y := RV.view (V.last A.up.up)
  exact (((vCls t.up.up.up).ord (vCls y)).mem (V.const H)).neg.imp
    (openD U.up k.up.up y)

theorem BorelNull.sub (h : BorelNull μ P) (f : ∀ x, T x → P x) : BorelNull μ T := by
  obtain ⟨Z,z,n,b⟩ := h
  exact ⟨Z,z,n,fun x t => b _ (f x t)⟩

theorem delete_rows (H Z : M.obj) :
    ∃ K, M.sub K (ProdObj M (C M) (C M)) ∧
      ∀ x y : Real M, M.atPair K x.v y.v ↔ ¬M.mem x.v Z ∧ ¬M.atPair H (cls x) (cls y) := by
  let a := vFirst (V.root M)
  let b := vSecond (V.root M)
  obtain ⟨K,e⟩ := sep (ProdObj M (C M) (C M)) ((a.mem (V.const Z)).neg.and
    (((vCls (RV.view a)).ord (vCls (RV.view b))).mem (V.const H)).neg)
  refine ⟨K,fun _ t => ((e _).mp t).1,fun x y => ?_⟩
  rw [Sets.atPair,e,and_iff_right (pair_mem ((C_spec _).mpr ⟨x,rfl⟩)
    ((C_spec _).mpr ⟨y,rfl⟩)),first_ord,second_ord,view_eq,view_eq]
  exact Iff.rfl

/-- The completed null-section interchange needed here, proved on the
literal deleted graph. Its joint event before deletion descends to E₀.
Both coordinates use the original native μ. -/
theorem deleted_swap (ad : AD M) (l : NativeFair M μ) (H Z K : M.obj)
    (z : M.mem Z (ActualBorel M)) (e : read M μ Z = M.empty)
    (k : ∀ x y : Real M, M.atPair K x.v y.v ↔ ¬M.mem x.v Z ∧ ¬M.atPair H (cls x) (cls y))
    (rows : ∀ x : Real M, BorelNull μ (fun y => M.atPair K x.v y.v)) :
    BorelNull μ (fun y => ¬BorelNull μ (fun x => M.atPair K x.v y.v)) := by
  have n : Null (fun x : Real M => M.mem x.v Z) :=
    from_borel ad l (fun t => t.v.mem (V.const _)) ⟨Z,z,e,fun _ => id⟩
  have joint : Null (fun x => ¬pairedTest M H x) := by
    rcases decide ad (paired_region H) (paired_stable H) with h|h
    · exfalso
      obtain ⟨x,u,v⟩ := meet ((conull (fun x : Real M => ¬M.mem x.v Z)).mpr
        (n.sub fun _ t => not_not.mp t)) ((forward M).sections ad (paired_region H) h)
      have a : Null (fun y => pairedTest M H (join x y)) := not_not.mp v
      have b : Null (fun y => M.atPair K x.v y.v) :=
        from_borel ad l (fun t => ((V.const _).ord t.v).mem (V.const _)) (rows x)
      apply proper M
      apply (a.either b).sub
      intro y _
      exact or_iff_not_imp_left.mpr (fun t => (k _ _).mpr ⟨u,fun c => t ((paired_join _ _ _).mpr c)⟩)
    exact h
  let F := fun y => ¬Null (fun x => ¬pairedTest M H (join x y))
  have d : Region M F := by
    intro Γ A r t
    apply D.neg; apply D.allN; apply D.exR
    let i := Num.norm (V.last A)
    let U := RV.view (V.last A.up)
    apply D.and (boundD U i.up)
    apply D.allR
    let x := RV.view (V.last A.up.up)
    exact (paired_region H (x.join t.up.up.up)).neg.imp (openD U.up i.up.up x)
  apply (to_borel ad l d ((backward M).sections ad (fun t => (paired_region H t).neg) joint)).sub
  intro y u v
  apply u
  apply to_borel ad l (fun t => (t.v.ord (V.const y.v)).mem (V.const K))
  exact v.sub fun x b => fun a => ((k x y).mp b).2 ((paired_join _ _ _).mp a)

theorem no_conflict (ad : AD M) (l : NativeFair M μ) : ¬Fair.Conflict M := by
  rintro ⟨H,a,b⟩
  obtain ⟨Z,z,e,h⟩ := (conull_iff ad l (dRows H)).mp a
  obtain ⟨K,_,k⟩ := delete_rows H Z
  have rows (x : Real M) : BorelNull μ (fun y => M.atPair K x.v y.v) := by
    by_cases rx : M.mem x.v Z
    · exact ⟨Z,z,e,fun y t => (((k _ _).mp t).1 rx).elim⟩
    have u := not_not.mp (mt (h x) rx)
    exact ((conull_iff ad l (P:=fun y => M.atPair H (cls x) (cls y))
      (fun t => ((V.const _).ord (vCls t)).mem (V.const _))).mp u).sub
      fun y r => ((k x y).mp r).2
  obtain ⟨W,w,f,g⟩ := deleted_swap ad l H Z K z e k rows
  have wn : Null (fun y : Real M => M.mem y.v W) :=
    from_borel ad l (fun t => t.v.mem (V.const _)) ⟨W,w,f,fun _ => id⟩
  obtain ⟨y,t,s⟩ := meet (P:=fun y => Conull M fun x => ¬M.atPair H (cls x) (cls y)) b wn
  have n := not_not.mp (mt (g y) s)
  have u : Null (fun x => M.atPair K x.v y.v) :=
    from_borel ad l (fun a => (a.v.ord (V.const _)).mem (V.const _)) n
  have zn : Null (fun x : Real M => M.mem x.v Z) :=
    from_borel ad l (fun a => a.v.mem (V.const _)) ⟨Z,z,e,fun _ => id⟩
  obtain ⟨x,o,v⟩ := meet t (zn.either u)
  exact v (.inr ((k x y).mpr ⟨fun a => v (.inl a),o⟩))

end IU882.Coin
