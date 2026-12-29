import RR.ModelGrowingPairs
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Energy
variable {F H : Real M → N M} {c : Coins m} {Y : Γ → Real M} {r : Rays M}

variable {U W₁ T W' : Real M → N M}

def dot (c : Coins m) (F H : Real M → N M) :=
  mass c (fun x => times (F x) (H x))

theorem dotD (c : Coins m) {f g : Γ → Real M → N M}
    (a : Num A.up (fun z => f z.1 (point c (asN M z.2))))
    (b : Num A.up (fun z => g z.1 (point c (asN M z.2)))) :
    Num A (fun z => dot c (f z) (g z)) :=
  massD c (f:=fun z x => times (f z x) (g z x)) (timesD a b)

theorem dot_comm (c : Coins m) (F H : Real M → N M) : dot c F H = dot c H F := by
  unfold dot
  exact congrArg (mass c) (funext (fun x => times_comm _ _))

theorem dot_plus (c : Coins m) (u : Measured F) (v : Measured H) (a : Measured T) :
    dot c (fun x => plus (F x) (H x)) T = plus (dot c F T) (dot c H T) := by
  simp only [dot,add_times]
  exact mass_plus c (F:=fun x => times (F x) (T x)) (H:=fun x => times (H x) (T x))
    (fun x => timesD (u x) (a x)) (fun x => timesD (v x) (a x))

def Orth (c : Coins m) (F H U W₁ : Real M → N M) :=
  plus (dot c F U) (dot c H W₁) = plus (dot c F W₁) (dot c H U)

theorem Orth.sym {c : Coins m} (h : Orth c F H U W₁) : Orth c U W₁ F H := by
  unfold Orth at *
  rw [dot_comm c U,dot_comm c W₁,dot_comm c U,dot_comm c W₁,comm (dot c H U)]
  exact h

theorem Orth.add {c : Coins m}
    (f : Measured F) (g : Measured H) (u : Measured U) (v : Measured W₁)
    (p : Measured T) (q : Measured W')
    (a : Orth c F H U W₁) (b : Orth c T W' U W₁) :
    Orth c (fun x => plus (F x) (T x)) (fun x => plus (H x) (W' x)) U W₁ := by
  unfold Orth at *
  rw [dot_plus c f p u,dot_plus c g q v,dot_plus c f p v,dot_plus c g q u,
    add_swap,a,b,add_swap (dot c F W₁)]

def Scalar (X : N M → Real M → N M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {I : Γ → N M} {Y : Γ → Real M},
    Num A I → RV A Y → Num A (fun z => X (I z) (Y z))

variable {X Z : N M → Real M → N M} {D₀ : N M → Prop}
theorem Scalar.row (a : Scalar X) (i : N M) : Measured (X i) :=
  fun y => a (Num.const _) y

def partialSum (X : N M → Real M → N M) (n : N M) (x : Real M) :=
  sigma n (fun i => X i x)

theorem sumD (a : Scalar X) : Scalar (partialSum X) :=
  fun {_ _ _ Y} i y => sigmaD (F:=fun z j => X j (Y z)) i (a (Num.norm (V.last _)) y.up)

theorem sum0 (a : Scalar X) : partialSum X 0 = fun _ => 0 :=
  funext fun _ => sigma0 (graph_exists (a (Num.norm (V.root M)) (RV.const _)))

theorem sumS (a : Scalar X) (i : N M) :
    partialSum X (S i) = fun x => plus (partialSum X i x) (X i x) :=
  funext fun _ => sigmaS (graph_exists (a (Num.norm (V.root M)) (RV.const _))) i

theorem dotScalar (c : Coins m) (a : Scalar X) (u : Measured U) {I : Γ → N M} (i : Num A I) :
    Num A (fun z => dot c (X (I z)) U) :=
  let x := pointD c (Num.norm (V.last A))
  dotD c (f:=fun z => X (I z)) (g:=fun _ => U) (a i.up x) (u x)

theorem orth_sum (c : Coins m) (a : Scalar X) (b : Scalar Z) (u : Measured U)
    (v : Measured W₁) (h : ∀ i, i < n → Orth c (X i) (Z i) U W₁) :
    Orth c (partialSum X n) (partialSum Z n) U W₁ := by
  apply D.ind (r:=fun j => j ≤ n → Orth c (partialSum X j) (partialSum Z j) U W₁) _ _ _ n (refl _)
  · let j := Num.norm (V.root M)
    exact (j.le (Num.const n)).imp
      (((dotScalar c (sumD a) u j).add (dotScalar c (sumD b) v j)).eq
        ((dotScalar c (sumD a) v j).add (dotScalar c (sumD b) u j)))
  · intro _
    rw [sum0 a,sum0 b]
    exact comm _ _
  intro j ih l
  rw [sumS a,sumS b]
  exact Orth.add (Scalar.row (sumD a) j) (Scalar.row (sumD b) j) u v (a.row j) (b.row j)
    (ih (le_of_lt (Sle.mp l))) (h j (Sle.mp l))

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
