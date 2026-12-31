import CohenInternal.Defined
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

open Listing.Path (timeD eqD)

theorem genericD {x y : Γ → Real M} (a : RV C x) (b : RV C y) :
    D C (fun t => OneGeneric (x t) (y t)) := by
  let P := fun z (s : M.obj) => ∀ W : Real M,
    Computes (bit (x z)) (val M s) → Enumerates (val M s) W → ∀ j,
    OpenAt W j (y z) ∨ ∃ n, ∀ r, Agree (y z) r n → ¬OpenAt W j r
  apply D.congr (p:=fun z => ∀ s, P z s)
  · apply D.all
    apply allR
    let f := (FnV.rd (V.last C)).up
    let w := RV.view (V.last C.up)
    apply D.imp (D.comp a.up.up.bit f)
    apply D.imp (enumeratesD f w)
    apply D.allN
    let j := Num.norm (V.last C.up.up)
    apply D.or (openD w.up j b.up.up.up)
    apply D.exN
    let n := Num.norm (V.last C.up.up.up)
    apply allR
    let r := RV.view (V.last C.up.up.up.up)
    exact (agreeD b.up.up.up.up.up r n.up).imp (openD w.up.up.up j.up.up r).neg
  intro z
  constructor
  · intro h g W c u
    obtain ⟨s,d⟩ := c.1
    have q := h s W
    rw [d.fun_eq] at q
    exact q c u
  exact fun h s W => h _ W

def Clause (A W : Real M) (n : N M) (T : M.obj) (i : N M) :=
  (bit W i = 1 → MartinLof (bank A T n i) (atTime M T i) ∧
    ∀ j, i = S j → Mixed A (bank A T n j) (atTime M T j) (atTime M T i)) ∧
  (bit W i ≠ 1 → OneGeneric (bank A T n i) (atTime M T i) ∧
    Category A (bank A T n i) (atTime M T i))

def Good (A W : Real M) (n l : N M) (T : M.obj) :=
  ∀ i, i < l → Clause A W n T i

theorem clauseD (A W : Real M) (n : N M) (t : V C F) (i : Num C I) :
    D C (fun z => Clause A W n (F z) (I z)) := by
  let b := banksD A n t i
  let g := timeD t i
  let l := (bitD (RV.const W) i).eq (Num.const 1)
  apply D.and _ (l.neg.imp ((genericD b g).and (categoryD (RV.const A) b g)))
  apply D.imp l
  apply D.and (mlD b g)
  apply D.allN
  let j := Num.norm (V.last C)
  exact (i.up.eq j.s).imp (mixedD (RV.const A) (banksD A n t.up j) (timeD t.up j) g.up)

theorem goodD (A W : Real M) (n : N M) (l : Num C I) (t : V C F) :
    D C (fun z => Good A W n (I z) (F z)) := by
  apply D.allN
  let j := Num.norm (V.last C)
  exact (j.lt l.up).imp (clauseD A W n t.up j)

end CohenWords.Internal
