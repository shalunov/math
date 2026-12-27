import IU863Sum
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 4400

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels.Walsh
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}
variable {n m l : N M}
open Masking Vote


def ZII (F : N M → N M → Z M) :=
  ∀ ⦃Γ : Type u⦄ ⦃A : Ctx M Γ⦄ ⦃i j : Γ → N M⦄, Num A i → Num A j →
    ZV A (fun t => F (i t) (j t))

variable {F : N M → N M → Z M}
theorem ZII.row (d : ZII F) (i : N M) : ZI (F i) := fun _ _ _ p => d (Num.const _) p
theorem ZII.col (d : ZII F) (i : N M) : ZI (fun j => F j i) := fun _ _ _ p => d p (Num.const _)
theorem ZII.across (d : ZII F) (m : N M) : ZI (fun i => sum m (F i)) := by
  intro Γ A i v
  exact sumD (F:=fun t => F (i t)) (Num.const _) (d v.up (Num.norm (V.last _)))

theorem exchange (d : ZII F) (n m : N M) :
    sum n (fun i => sum m (F i)) = sum m (fun j => sum n (fun i => F i j)) := by
  have e (n) : ZI (fun j => sum n (fun i => F i j)) := by
    intro Γ A j v
    exact sumD (F:=fun t i => F i (j t)) (Num.const _) (d (Num.norm (V.last _)) v.up)
  apply D.ind (r:=fun n => sum n (fun i => sum m (F i)) =
    sum m (fun j => sum n (fun i => F i j))) _ _ _ n
  · let p := Num.norm (V.root M)
    apply ((d.across m).atSum p).eq
    apply sumD (F:=fun t j => sum (asN M t) (fun i => F i j)) (Num.const m)
    exact sumD (F:=fun t i => F i (asN M t.2)) p.up
      (d (Num.norm (V.last _)) (Num.norm (V.last _)).up)
  · rw [sum0 (d.across m)]
    have h := sumEq (n:=m) (e 0) (ziC 0) (fun j _ => sum0 (d.col j))
    rw [h,sumC]; grind
  intro i h
  rw [sums (d.across m),h,← sumAdd m (e i) (d.row i)]
  exact sumEq ((e i).add (d.row i)) (e (S i)) (fun j _ => (sums (d.col j) i).symm)

def oneAt (P : Prop) (c : Z M) := if P then c else 0

theorem oneD {p : Γ → Prop} {F : Γ → Z M} (a : D A p) (b : ZV A F) :
    ZV A (fun t => oneAt (p t) (F t)) := ZV.cond a b (ZV.const _)
theorem one_yes {P : Prop} (h : P) (c : Z M) : oneAt P c = c := ite_eq_left h
theorem one_no {P : Prop} (h : ¬P) (c : Z M) : oneAt P c = 0 := ite_eq_right h

syntax "ws1" : tactic
macro_rules
  | `(tactic| ws1) => `(tactic| first
    | with_reducible apply ZV.const | with_reducible apply ZV.add
    | with_reducible apply ZV.sub | with_reducible apply ZV.mul
    | with_reducible apply ZV.nat | with_reducible apply ZV.neg
    | with_reducible apply oneD | with_reducible apply ZV.eq
    | with_reducible apply ZV.le | with_reducible apply timesD
    | with_reducible apply unwordD | with_reducible apply moveX
    | jl1)
macro "ws" : tactic => `(tactic| repeat' ws1)

theorem sumPoint (n j : N M) (c : Z M) :
    sum n (fun i => oneAt (i = j) c) = oneAt (j < n) c := by
  have d : ZI (fun i => oneAt (i = j) c) := by intro Γ A i v; ws
  apply D.ind (r:=fun n => sum n (fun i => oneAt (i = j) c) = oneAt (j < n) c) _ _ _ n
  · exact (d.atSum (Num.norm (V.root _))).eq (oneD ((Num.const _).lt (Num.norm (V.root _))) (ZV.const _))
  · rw [sum0 d,one_no (lt0 _)]
  intro i h; rw [sums d,h]
  rcases split_lt j i with v|v
  · rw [one_yes v,one_no (Ne.symm (ne_of_lt v)),one_yes (IU823FO.trans v (next _))]; grind
  rw [one_no (nlt v)]
  rcases v with rfl|v
  · rw [one_yes rfl,one_yes (next _)]; grind
  rw [one_no (ne_of_lt v),one_no (nlt (Sle.mpr v))]; grind

theorem sumSingle {G : N M → Z M} (d : ZI G) {j : N M} (l : j < n)
    (e : ∀ i, i < n → i ≠ j → G i = 0) : sum n G = G j := by
  have r : ZI (fun i => oneAt (i = j) (G j)) := by intro Γ A i v; ws
  rw [sumEq d r (n:=n) (by
    intro i h
    by_cases g : i = j
    · rw [one_yes g,g]
    rw [one_no g,e _ h g]),sumPoint,one_yes l]
end IU863.Labels.Walsh
end
