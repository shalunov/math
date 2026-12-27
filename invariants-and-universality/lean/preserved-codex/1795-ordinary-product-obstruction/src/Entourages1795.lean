import Targets1795

/-! Local entourage refinements. The decoder will use a separating
countable basis or iterate these one-step controls by internal recursion. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V : SetObj.{u}}
variable {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}} {p q : A → Prop}
variable {O K Rl : S.{u}}
variable {h a b t s i j w r : A → S.{u}} 
namespace Hosts
variable (H : Hosts V) (C : Coding V O K Rl)
  {L : List S.{u}} {host arg key seq token argSlot time value : S.{u}}

def allPts (h : S.{u}) (p : S.{u} → Prop) := ∀ x ∈ H.pool, H.pt h x → p x

def shrink (h a b : S.{u}) :=
  H.allPts h fun x => H.allPts h fun y => H.allPts h fun z =>
    H.near h b x y → (H.near h b x z → H.near h a y z) ∧
      (H.near h b y z → H.near h a x z)

def uniformMul (h a b : S.{u}) :=
  H.allPts h fun x => H.allPts h fun y => H.allPts h fun z =>
    H.allPts h fun x' => H.allPts h fun y' => H.allPts h fun z' =>
      H.mul h x y z → H.mul h x' y' z' →
      H.near h b x x' → H.near h b y y' → H.near h a z z'

theorem allD (hh : T c R h) {p : S.{u} × A → Prop}
    (d : D c (bind m R) p) : D c R (fun w => H.allPts (h w) (fun x => p (x,w))) :=
  (con c H.poolIn).all ((H.ptD hh.wk (var c)).imp d)

theorem shrinkD (hh : T c R h) (ha : T c R a) (hb : T c R b) :
    D c R (fun w => H.shrink (h w) (a w) (b w)) := by
  let R' := bind m (bind m (bind m R))
  have u := hh.wk.wk.wk
  have v := ha.wk.wk.wk
  have r := hb.wk.wk.wk
  have x' : T c R' (fun w => w.2.2.1) := (var c).wk.wk
  have y' : T c R' (fun w => w.2.1) := (var c).wk
  have z' : T c R' Prod.fst := var c
  exact H.allD hh (H.allD hh.wk (H.allD hh.wk.wk
    ((H.nearD u r x' y').imp (((H.nearD u r x' z').imp (H.nearD u v y' z')).and
      ((H.nearD u r y' z').imp (H.nearD u v x' z'))))))

theorem uniformMulD (hh : T c R h) (ha : T c R a) (hb : T c R b) :
    D c R (fun w => H.uniformMul (h w) (a w) (b w)) := by
  let R' := bind m (bind m (bind m (bind m (bind m (bind m R)))))
  have u := hh.wk.wk.wk.wk.wk.wk
  have v := ha.wk.wk.wk.wk.wk.wk
  have r := hb.wk.wk.wk.wk.wk.wk
  have x₁ : T c R' (fun w => w.2.2.2.2.2.1) := (var c).wk.wk.wk.wk.wk
  have y₁ : T c R' (fun w => w.2.2.2.2.1) := (var c).wk.wk.wk.wk
  have z₁ : T c R' (fun w => w.2.2.2.1) := (var c).wk.wk.wk
  have x₂ : T c R' (fun w => w.2.2.1) := (var c).wk.wk
  have y₂ : T c R' (fun w => w.2.1) := (var c).wk
  have z₂ : T c R' Prod.fst := var c
  have body := (H.mulD u x₁ y₁ z₁).imp ((H.mulD u x₂ y₂ z₂).imp
    ((H.nearD u r x₁ x₂).imp ((H.nearD u r y₁ y₂).imp (H.nearD u v z₁ z₂))))
  exact H.allD hh (H.allD hh.wk (H.allD hh.wk.wk
    (H.allD hh.wk.wk.wk (H.allD hh.wk.wk.wk.wk (H.allD hh.wk.wk.wk.wk.wk body)))))

def compatibleProducts (O K h s : S.{u}) :=
  H.allPts h fun x => H.allPts h fun y => H.allPts h fun z =>
    H.allPts h fun x' => H.allPts h fun y' => H.allPts h fun z' =>
      H.mul h x y z → H.mul h x' y' z' →
      H.close O K h s x x' → H.close O K h s y y' → H.close O K h s z z'

def step (host e a b : S.{u}) :=
  H.basic host a e → H.basic host b e ∧ H.shrink host a b ∧ H.uniformMul host a b

def uniform (K host e : S.{u}) :=
  ∀ a ∈ K, H.basic host a e →
    ∃ b ∈ K, H.basic host b e ∧ H.shrink host a b ∧ H.uniformMul host a b

theorem stepD (c : Frame V m) {e : S.{u}} (hh : host ∈ V) (he : e ∈ V) :
    Relation c (H.step host e) := fun x y =>
  (H.basicD (con c hh) x (con c he)).imp
    ((H.basicD (con c hh) y (con c he)).and ((H.shrinkD (con c hh) x y).and
      (H.uniformMulD (con c hh) x y)))

end Hosts

end IU1795.Ordinary
end
