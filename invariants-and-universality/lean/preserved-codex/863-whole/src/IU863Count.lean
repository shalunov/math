import IU863Mass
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


theorem restricted {P Q : N M → Prop} {f : Fn M}
    (r : Inside f) (u : Lists Q m f) (g : LocalPred M P) (d : Card P n)
    (b : ∀ i, P i → Q i) : sum m (fun i => oneAt (P (f i)) 1) = num n := by
  obtain ⟨v,w⟩ := d
  let F := fun i j => oneAt (f i = val M v j) (1 : Z M)
  have t : ZII F := by
    intro Γ A i j x y
    exact oneD (((FnV.fixed r).call x).eq (Num.val (V.const _) y)) (.const _)
  have a : ZI (fun i => oneAt (P (f i)) 1) :=
    fun _ _ _ e => oneD (g ((FnV.fixed r).call e)) (.const _)
  have l (i : N M) (_e : i < m) : oneAt (P (f i)) 1 = sum n (F i) := by
    by_cases h : P (f i)
    · obtain ⟨j,x,q⟩ := (w.2 _).mp h
      rw [one_yes h,sumSingle (t.row i) x (by
        intro z p y
        exact one_no (fun eq => y (w.1 _ _ p x (eq.symm.trans q.symm))) _)]
      exact (one_yes q.symm _).symm
    rw [one_no h,sumEq (t.row i) (ziC 0) (n:=n) (by
      intro j x
      exact one_no (fun eq : f i = val M v j => h (eq.symm ▸ w.has x)) _),sumC]; grind
  have c (j : N M) (e : j < n) : sum m (fun i => F i j) = 1 := by
    obtain ⟨i,x,q⟩ := (u.2 _).mp (b _ (w.has e))
    rw [sumSingle (t.col j) x (by
      intro z p y; exact one_no (fun eq => y (u.1 _ _ p x (eq.trans q.symm))) _)]
    exact one_yes q _
  have z : ZI (fun j => sum m (fun i => F i j)) :=
    ZII.across (F:=fun j i => F i j) (fun _ _ _ _ p q => t q p) m
  rw [sumEq a (t.across n) l,exchange t,sumEq z (ziC 1) c,sumC]
  grind

def weight (P : Real M → Prop) (x : Real M) : Z M := oneAt (P x) 1
theorem weightR {P : Real M → Prop} (p : Region M P) : ZR (weight P) :=
  fun _ _ _ u => oneD (p u) (ZV.const _)

theorem massSize {P : Real M → Prop} (p : Region M P) (d : Local m P) :
    mass m (weight P) = num (size P m) := by
  have h : Inside (words m) := fnVal _ _
  have g := restricted h (word_list m) (slice_local p m) (size_card p m)
    (fun _ ⟨a,v,_⟩ => ⟨a,v⟩)
  rw [← g]
  apply sumEq ((weightR p).array m)
    (fun _ _ _ u => oneD (slice_local p m ((FnV.fixed h).call u)) (ZV.const _))
  intro i e
  rw [← sample_word e]
  exact congrArg (fun x => oneAt x 1)
    (propext ⟨fun f => ⟨_,rfl,f⟩,from_slice d⟩)

theorem scaleMass {P : Real M → Prop} (p : Region M P) (d : Local m P) (v : m ≤ l) :
    mass l (weight P) * volume m = mass m (weight P) * volume l := by
  rw [massSize p (d.upward v),massSize p d]
  obtain ⟨j,rfl⟩ := apart v
  rw [size_scale p d]
  unfold volume pow
  rw [stretch_assoc,num_stretch _ j,num_stretch (stretch _ _) j]
  grind
end IU863.Labels.Walsh
end
