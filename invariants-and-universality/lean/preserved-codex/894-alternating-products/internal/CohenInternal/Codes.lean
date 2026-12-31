import CohenInternal.Adversary
import RR.ModelSwap
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Reading Listing.Lottery Listing.Lottery.Shift

variable {F₀ : N M → N M → Prop} {r t h l b₀ : N M}

variable {D₀ D₁ : N M → Prop} {x y : Γ → Real M} {K₀ : Γ → N M}

open Representation (indexed)
variable {L₀ : Series M} {u c₀ a₁ : N M}

variable {g : Grid n w} {s₀ z l₀ : N M}

def GridCode (n w e : N M) := Lists (Box n w) (volume w n) (look e)

theorem gridCodeD (n : Num C I) (w : Num C J) (e : Num C K₀) :
    D C (fun z => GridCode (I z) (J z) (K₀ z)) := by
  let b := volumeD w n
  apply D.and
  · apply D.allN;apply D.allN
    let i := (Num.norm (V.last C)).up
    let j := Num.norm (V.last C.up)
    exact (i.lt b.up.up).imp ((j.lt b.up.up).imp
      (((e.up.up.look i).eq (e.up.up.look j)).imp (i.eq j)))
  apply D.allN
  let i := Num.norm (V.last C)
  apply D.iff (boxD n.up w.up i)
  apply D.exN
  let j := Num.norm (V.last C.up)
  exact (j.lt b.up.up).and ((e.up.up.look j).eq i.up)

theorem grid_exists (n w : N M) : ∃ e, GridCode n w e := by
  obtain ⟨x,h⟩ := box_card w n
  refine ⟨tab (volume w n) (val M x),?_,fun z => ?_⟩
  · intro i j a b e
    rw [look_tab (fnVal _ _) a,look_tab (fnVal _ _) b] at e
    exact h.1 _ _ a b e
  rw [h.2]
  exact ⟨fun ⟨i,t,a⟩ => ⟨i,t,(look_tab (fnVal _ _) t).trans a⟩,
    fun ⟨i,t,a⟩ => ⟨i,t,(look_tab (fnVal _ _) t).symm.trans a⟩⟩

def canon (n w : N M) : Grid n w :=
  ⟨look (minim (GridCode n w)),look_in _,
    (min_spec (P:=GridCode n w) (fun e => gridCodeD (Num.const _) (Num.const _) e)
      (grid_exists n w)).1⟩

theorem canonD (n : Num C I) (w : Num C J) (s : Num C K₀) :
    Num C (fun z => (canon (I z) (J z)).enumer (K₀ z)) :=
  (minD (P:=fun z => GridCode (I z) (J z))
    (gridCodeD n.up w.up (Num.norm (V.last _)))).look s

theorem volume_positive (n : N M) (h : 0 < w) : 0 < volume w n := by
  obtain ⟨u,t⟩ := box_card w n
  have d := (t.2 _).mp (box_tab (n:=n) (inside_const 0) (fun _ _ => h))
  obtain ⟨i,b,_⟩ := d
  exact llt (zle _) b

end CohenWords.Internal
