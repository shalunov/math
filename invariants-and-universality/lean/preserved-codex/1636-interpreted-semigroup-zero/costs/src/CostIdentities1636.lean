import CostFamily1636

/-! Evaluation of the two binary laws of a reduct, with variables
x, y, z and a distinguished neutral element when present. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}

inductive Expr3
  | x | y | z | unit
  | mul (a b : Expr3)
  | bracket (a b : Expr3)

def Eval3 {V : Ultra A} (F G e x y z : Obj V) : Expr3 → Obj V → Prop
  | .x, w => w = x
  | .y, w => w = y
  | .z, w => w = z
  | .unit, w => w = e
  | .mul a b, w => ∃ u v, Eval3 F G e x y z a u ∧ Eval3 F G e x y z b v ∧ App F u v w
  | .bracket a b, w => ∃ u v, Eval3 F G e x y z a u ∧ Eval3 F G e x y z b v ∧ App G u v w

def Identity3 {V : Ultra A} (D F G e : Obj V) (a b : Expr3) :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, ∀ w, Eval3 F G e x y z a w ↔ Eval3 F G e x y z b w

theorem Eval3.unique {X F G e x y z u v : Obj U} (f : Binary X F) (g : Binary X G)
    (t : Expr3) (hu : Eval3 F G e x y z t u) (hv : Eval3 F G e x y z t v) : u = v := by
  induction t generalizing u v with
  | x | y | z | unit => simp only [Eval3] at hu hv;exact hu.trans hv.symm
  | mul a b ia ib | bracket a b ia ib =>
    simp only [Eval3] at hu hv
    obtain ⟨i,j,hi,hj,h⟩ := hu
    obtain ⟨k,l,hk,hl,r⟩ := hv
    rw [ia hi hk,ib hj hl] at h
    first | exact Arr.unique f h r | exact Arr.unique g h r

theorem Eval3.total {X F G e x y z : Obj U} (f : Binary X F) (g : Binary X G)
    (he : e ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (t : Expr3) :
    ∃ w ∈ X, Eval3 F G e x y z t w := by
  induction t with
  | x => exact ⟨_,hx,by simp only [Eval3]⟩
  | y => exact ⟨_,hy,by simp only [Eval3]⟩
  | z => exact ⟨_,hz,by simp only [Eval3]⟩
  | unit => exact ⟨_,he,by simp only [Eval3]⟩
  | mul a b ia ib =>
    obtain ⟨i,hi,h⟩ := ia
    obtain ⟨j,hj,k⟩ := ib
    obtain ⟨w,hw,p⟩ := Arr.value f ((pair_iff U ..).mpr ⟨hi,hj⟩)
    exact ⟨_,hw,by rw [Eval3];exact ⟨i,j,h,k,p⟩⟩
  | bracket a b ia ib =>
    obtain ⟨i,hi,h⟩ := ia
    obtain ⟨j,hj,k⟩ := ib
    obtain ⟨w,hw,p⟩ := Arr.value g ((pair_iff U ..).mpr ⟨hi,hj⟩)
    exact ⟨_,hw,by rw [Eval3];exact ⟨i,j,h,k,p⟩⟩

namespace SectionName
variable {F G E X Y Z D : ∀ V : Ultra A, Obj V}

theorem eval3 (f : SectionName F) (g : SectionName G) (e : SectionName E)
    (x : SectionName X) (y : SectionName Y) (z : SectionName Z)
    (t : Expr3) (w : Name A) :
    Local (fun V => Eval3 (F V) (G V) (E V) (X V) (Y V) (Z V) t (obj V w)) := by
  induction t generalizing w with
  | x => simp only [Eval3];exact (raw w).equal x
  | y => simp only [Eval3];exact (raw w).equal y
  | z => simp only [Eval3];exact (raw w).equal z
  | unit => simp only [Eval3];exact (raw w).equal e
  | mul a b ia ib =>
    simp only [Eval3]
    exact Local.ex fun u => Local.ex fun v =>
      (ia u).and ((ib v).and (f.app (raw u) (raw v) (raw w)))
  | bracket a b ia ib =>
    simp only [Eval3]
    exact Local.ex fun u => Local.ex fun v =>
      (ia u).and ((ib v).and (g.app (raw u) (raw v) (raw w)))

theorem identity3 (d : SectionName D) (f : SectionName F) (g : SectionName G)
    (e : SectionName E) (a b : Expr3) :
    Local (fun V => Identity3 (D V) (F V) (G V) (E V) a b) := by
  unfold Identity3
  exact Local.all fun x => ((raw x).belongs d).imp (Local.all fun y =>
    ((raw y).belongs d).imp (Local.all fun z => ((raw z).belongs d).imp
      (Local.all fun w => (f.eval3 g e (raw x) (raw y) (raw z) a w).iff
        (f.eval3 g e (raw x) (raw y) (raw z) b w))))
end SectionName
end IU.Model1636.Extension
