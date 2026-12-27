import IU222DirectionOrbit
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Directions
open IU863.Labels.Walsh (toggleBit toggled toggleD)
set_option maxHeartbeats 8000000
variable {d n i j p q k b : N M} {s t r u v w x C E : Real M} {G : M.obj}
    {R : Real M → Real M → Prop} {F : Real M → N M → N M → Prop}


def Flags (M : Model.{u}) (F : Real M → N M → N M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {r : Γ → Real M} {i v : Γ → N M},
    RV A r → Num A i → Num A v → D A (fun z => F (r z) (i z) (v z))

def Same (F : Real M → N M → N M → Prop) (n d : N M) (r s t : Real M) :=
  ∀ i, i < n → (F r i (Cyl s d) ↔ F r i (Cyl t d))

theorem sameD (f : Flags M F) (n d : N M) {r s t : Γ → Real M}
    (a : RV A r) (u : RV A s) (v : RV A t) :
    D A (fun z => Same F n d (r z) (s z) (t z)) := by
  let i := Num.norm (V.last A)
  exact D.allN ((i.lt (Num.const _)).imp
    ((f a.up i (cylD u.up (Num.const _))).iff (f a.up i (cylD v.up (Num.const _)))))

def Signs (F : Real M → N M → N M → Prop) (n d : N M) (r s : Real M) (i : N M) :=
  (i = n ∧ Nonzero d s) ∨ (i < n ∧ F r i (Cyl s d))

def marks (F : Real M → N M → N M → Prop) (n d : N M) (r s : Real M) :=
  tape (fun i => if Signs F n d r s i then 1 else 0)

theorem signsD (f : Flags M F) (n d : N M) {r s : Γ → Real M} {i : Γ → N M}
    (a : RV A r) (u : RV A s) (h : Num A i) :
    D A (fun z => Signs F n d (r z) (s z) (i z)) := by
  let j := Num.norm (V.last A)
  have w : D A (fun z => Nonzero d (s z)) :=
    D.exN ((j.lt (Num.const _)).and ((bitD u.up j).eq (Num.const _)))
  exact ((h.eq (Num.const _)).and w).or ((h.lt (Num.const _)).and (f a h (cylD u (Num.const _))))

theorem marksD (f : Flags M F) (n d : N M) {r s : Γ → Real M} (a : RV A r) (u : RV A s) :
    RV A (fun z => marks F n d (r z) (s z)) :=
  FnV.tape (Num.cond (signsD f n d a.up u.up (Num.norm (V.last A))) (Num.const _) (Num.const _))

theorem marks_bit (f : Flags M F) (n d : N M) (r s : Real M) (i : N M) :
    bit (marks F n d r s) i = 1 ↔ Signs F n d r s i := by
  have h : Inside (fun j => if Signs F n d r s j then 1 else 0) :=
    graph_exists (Num.cond (signsD f n d (RV.const _) (RV.const _) (Num.norm (V.root M)))
      (Num.const _) (Num.const _))
  rw [marks,h.bit_tape]
  by_cases v : Signs F n d r s i
  · rw [ite_eq_left v]; simp [IU823FO.bool,nz,v]
  rw [ite_eq_right v]; simp [IU823FO.bool,Ne.symm nz,v]

theorem read_marks (f : Flags M F)
    (h : Agree (marks F n d r s) (marks F n d r t) (S n)) :
    (Nonzero d s ↔ Nonzero d t) ∧ Same F n d r s t := by
  have g (i) (l : i ≤ n) : Signs F n d r s i ↔ Signs F n d r t i := by
    rw [← marks_bit f,← marks_bit f,h i (ltS.mpr l)]
  constructor
  · simpa only [Signs,ir,and_false,false_and,true_and,or_false] using g n (refl _)
  intro i l
  have u : i ≠ n := fun e => ir _ (e ▸ l)
  simpa only [Signs,l,u,false_and,true_and,false_or] using g i (.inr l)

end Directions
end IU222FO.Decode
