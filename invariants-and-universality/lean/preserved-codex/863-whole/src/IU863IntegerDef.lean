import IU863Signed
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


def pos (z : Z M) := pick 0 (fun i => num i = z)
theorem reprN {z : Z M} (v : 0 ≤ z) : ∃ n, z = num n := by
  induction z using zInd with | _ x
  obtain ⟨p,q⟩ := x
  change dif 0 0 ≤ dif p q at v
  rw [difLe,zp,zp] at v
  obtain ⟨n,rfl⟩ := apart v
  refine ⟨n,(difEq _ _ _ _).mpr ?_⟩
  exact p0 _
theorem pos_value (z : Z M) : num (pos z) = if 0 ≤ z then z else 0 := by
  split
  next v =>
    obtain ⟨n,rfl⟩ := reprN v
    rw [pos,pick_spec (y:=n) (p:=fun i => num i = num n) rfl (fun _ h => neqZ.mp h)]
  next v =>
    have e : pos z = 0 := by
      apply Eq.symm; rw [pos,pick_iff]
      exact .inr ⟨rfl,fun ⟨x,f,_⟩ => v (f ▸ nn x)⟩
    rw [e,n0]
theorem rebuild (z : Z M) : dif (pos z) (pos (-z)) = z := by
  rw [ndif,pos_value,pos_value]; split <;> split <;> grind

def ZV (A : Ctx M Γ) (z : Γ → Z M) :=
  ∃ a b : Γ → N M, Num A a ∧ Num A b ∧ z = fun t => dif (a t) (b t)
variable {z w : Γ → Z M}
theorem ZV.const (c : Z M) : ZV A (fun _ => c) :=
  ⟨_,_,Num.const _,Num.const _,funext fun _ => (rebuild c).symm⟩
theorem ZV.nat (p : Num A i) : ZV A (fun t => num (i t)) :=
  ⟨_,_,p,Num.const 0,rfl⟩
theorem ZV.up (d : ZV A z) : ZV A.up (fun t => z t.1) := by
  obtain ⟨_,_,p,q,rfl⟩ := d; exact ⟨_,_,p.up,q.up,rfl⟩
theorem ZV.add (d : ZV A z) (e : ZV A w) : ZV A (fun t => z t + w t) := by
  obtain ⟨_,_,p,q,rfl⟩ := d; obtain ⟨_,_,u,v,rfl⟩ := e
  exact ⟨_,_,p.add u,q.add v,rfl⟩
theorem ZV.neg (d : ZV A z) : ZV A (fun t => -z t) := by
  obtain ⟨_,_,p,q,rfl⟩ := d; exact ⟨_,_,q,p,rfl⟩
theorem ZV.sub (d : ZV A z) (e : ZV A w) : ZV A (fun t => z t - w t) := by
  obtain ⟨_,_,p,q,rfl⟩ := d; obtain ⟨_,_,u,v,rfl⟩ := e
  exact ⟨_,_,p.add v,u.add q,rfl⟩
theorem ZV.mul (d : ZV A z) (e : ZV A w) : ZV A (fun t => z t * w t) := by
  obtain ⟨_,_,p,q,rfl⟩ := d; obtain ⟨_,_,u,v,rfl⟩ := e
  exact ⟨_,_,(timesD p u).add (timesD q v),(timesD p v).add (timesD q u),rfl⟩
theorem ZV.eq (d : ZV A z) (e : ZV A w) : D A (fun t => z t = w t) := by
  obtain ⟨_,_,p,q,rfl⟩ := d; obtain ⟨_,_,u,v,rfl⟩ := e
  exact ((p.add v).eq (q.add u)).congr (fun _ => (difEq _ _ _ _).symm)
theorem ZV.le (d : ZV A z) (e : ZV A w) : D A (fun t => z t ≤ w t) := by
  obtain ⟨_,_,p,q,rfl⟩ := d; obtain ⟨_,_,u,v,rfl⟩ := e
  exact (p.add v).le (q.add u)
theorem ZV.cond {P : Γ → Prop} (v : D A P) (d : ZV A z) (e : ZV A w) [DecidablePred P] :
    ZV A (fun t => if P t then z t else w t) := by
  obtain ⟨_,_,a,b,rfl⟩ := d; obtain ⟨_,_,c,h,rfl⟩ := e
  exact ⟨_,_,Num.cond v a c,Num.cond v b h,funext fun t => by dsimp; split <;> rfl⟩
theorem ZV.posN (d : ZV A z) : Num A (fun t => pos (z t)) :=
  Num.pick (r:=fun t n => num n = z t) ((ZV.nat (Num.norm (V.last _))).eq d.up)

def ZI (F : N M → Z M) :=
  ∀ ⦃Γ : Type u⦄ ⦃A : Ctx M Γ⦄ ⦃i : Γ → N M⦄, Num A i → ZV A (fun t => F (i t))
theorem ZI.of_base {F : N M → Z M}
    (v : ZV (base M) (fun t => F (asN M t))) : ZI F := by
  have p : Inside (fun i => pos (F i)) := graph_exists v.posN
  have q : Inside (fun i => pos (-F i)) := graph_exists v.neg.posN
  intro Γ A i u
  exact ⟨_,_,(FnV.fixed p).call u,(FnV.fixed q).call u,funext fun _ => (rebuild _).symm⟩

theorem num_stretch (a b : N M) : num (stretch a b) = num a * num (pow b) := by
  apply D.ind (r:=fun n => num (stretch a n) = num a * num (pow n)) _ _ _ b
  · let t := Num.norm (V.root M)
    exact (ZV.nat (stretchD (Num.const _) t)).eq
      ((ZV.const _).mul (ZV.nat (stretchD (Num.const _) t)))
  · rw [stretch_zero,pow,stretch_zero,n1]; grind
  intro n h; unfold pow at *
  rw [stretch_s,stretch_s,nadd,nadd,h]; grind
end IU863.Labels.Walsh
end
