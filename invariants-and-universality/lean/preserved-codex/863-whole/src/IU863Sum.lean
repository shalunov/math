import IU863IntegerDef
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


def tot (a : N M → N M) := iter 0 (fun i t => plus t (a i))
def sum (n : N M) (F : N M → Z M) :=
  dif (tot (fun i => pos (F i)) n) (tot (fun i => pos (-F i)) n)

theorem totD {a : Γ → Fn M} (d : Num A i) (h : FnV A a) :
    Num A (fun t => tot (a t) (i t)) :=
  Num.iter (s:=fun t j v => plus v (a t j)) (Num.const _) d
    ((Num.norm (V.last _)).add (Num.up h))

theorem sumD {F : Γ → N M → Z M} (d : Num A i)
    (h : ZV A.up (fun t => F t.1 (asN M t.2))) :
    ZV A (fun t => sum (i t) (F t)) :=
  ⟨_,_,totD (a:=fun t j => pos (F t j)) d h.posN,
    totD (a:=fun t j => pos (-F t j)) d h.neg.posN,rfl⟩

theorem totStep {a : Fn M} (h : Inside a) : Step (fun i t => plus t (a i)) :=
  fun i t => t.add ((FnV.fixed h).call i)
theorem tot0 {a : Fn M} (h : Inside a) : tot a 0 = 0 := iter_zero _ (totStep h)
theorem tots {a : Fn M} (h : Inside a) (n : N M) :
    tot a (S n) = plus (tot a n) (a n) := iter_succ _ (totStep h) _

variable {F G : N M → Z M}
theorem ZI.posI (h : ZI F) : Inside (fun i => pos (F i)) :=
  graph_exists (h (Num.norm (V.root _))).posN
theorem ZI.negI (h : ZI F) : Inside (fun i => pos (-F i)) :=
  graph_exists (h (Num.norm (V.root _))).neg.posN

theorem ZI.atSum (h : ZI F) (d : Num A i) : ZV A (fun t => sum (i t) F) :=
  sumD (F:=fun _ => F) d (h (Num.norm (V.last _)))

theorem sum0 (h : ZI F) : sum 0 F = 0 := by
  rw [sum,tot0 h.posI,tot0 h.negI,ndif,n0]; grind

theorem sums (h : ZI F) (n : N M) : sum (S n) F = sum n F + F n := by
  have u := rebuild (F n)
  rw [ndif] at u
  rw [sum,sum,tots h.posI,tots h.negI,ndif,ndif,nadd,nadd]
  grind

theorem sumLe (d : ZI F) (e : ZI G) (r : ∀ i, i < n → F i ≤ G i) :
    sum n F ≤ sum n G := by
  apply D.ind (r:=fun n => (∀ i, i < n → F i ≤ G i) → sum n F ≤ sum n G) _ _ _ n r
  · let v := Num.norm (V.root M)
    let u := Num.norm (V.last (base M))
    exact (D.allN (r:=fun t i => i < asN M t → F i ≤ G i)
      ((u.lt v.up).imp ((d u).le (e u)))).imp ((d.atSum v).le (e.atSum v))
  · intro _; rw [sum0 d,sum0 e]; grind
  intro j ih p
  rw [sums d,sums e]
  exact Lean.Grind.OrderedAdd.add_le_add (ih (fun _ y => p _ (IU823FO.trans y (next _)))) (p j (next _))

theorem sumEq (d : ZI F) (e : ZI G) (r : ∀ i, i < n → F i = G i) :
    sum n F = sum n G := by
  apply Std.IsPartialOrder.le_antisymm
  · exact sumLe d e (fun i x => by rw [r i x]; exact Std.IsPreorder.le_refl _)
  exact sumLe e d (fun i x => by rw [r i x]; exact Std.IsPreorder.le_refl _)

theorem ziC (c : Z M) : ZI (fun _ => c) := fun _ _ _ _ => ZV.const _
theorem ZI.add (d : ZI F) (e : ZI G) : ZI (fun i => F i + G i) := fun _ _ _ v => (d v).add (e v)
theorem ZI.sub (d : ZI F) (e : ZI G) : ZI (fun i => F i - G i) := fun _ _ _ v => (d v).sub (e v)
theorem ZI.mul (d : ZI F) (e : ZI G) : ZI (fun i => F i * G i) := fun _ _ _ v => (d v).mul (e v)
theorem sumC (n : N M) (c : Z M) : sum n (fun _ => c) = num n * c := by
  apply D.ind (r:=fun n => sum n (fun _ => c) = num n * c) _ _ _ n
  · let t := Num.norm (V.root M)
    exact ((ziC c).atSum t).eq ((ZV.nat t).mul (.const _))
  · rw [sum0 (ziC _),n0]; grind
  intro i h; rw [sums (ziC _),ns,h]; grind

theorem sumAdd (n : N M) (d : ZI F) (e : ZI G) :
    sum n (fun i => F i + G i) = sum n F + sum n G := by
  apply D.ind (r:=fun j => sum j (fun i => F i + G i) = sum j F + sum j G) _ _ _ n
  · let v := Num.norm (V.root M)
    exact ((d.add e).atSum v).eq ((d.atSum v).add (e.atSum v))
  · rw [sum0 (d.add e),sum0 d,sum0 e]; grind
  intro i h; rw [sums (d.add e),sums d,sums e,h]; grind

theorem sumMul (n : N M) (d : ZI F) (c : Z M) :
    sum n (fun i => c * F i) = c * sum n F := by
  have e := (ziC c).mul d
  apply D.ind (r:=fun j => sum j (fun i => c * F i) = c * sum j F) _ _ _ n
  · let v := Num.norm (V.root M)
    exact (e.atSum v).eq ((ZV.const _).mul (d.atSum v))
  · rw [sum0 e,sum0 d]; grind
  intro i h; rw [sums e,sums d,h]; grind
end IU863.Labels.Walsh
end
