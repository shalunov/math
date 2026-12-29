import RR.ModelSquareGap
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

local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩
local instance : Std.Associative (@times M) := ⟨fun a b c => (Grid.chain a b c).symm⟩
local instance : Std.Commutative (@times M) := ⟨times_comm⟩
variable {U W₁ : Real M → N M}

variable {P : N M → Prop} {X Z : N M → Real M → N M}

theorem normD (c : Coins m) {f g : Γ → Real M → N M}
    (a : Num A.up (fun z => f z.1 (point c (asN M z.2))))
    (b : Num A.up (fun z => g z.1 (point c (asN M z.2)))) :
    Num A (fun z => norm c (f z) (g z)) :=
  ((dotD c (f:=f) (g:=f) a a).add (dotD c (f:=g) (g:=g) b b)).cut
    ((dotD c (f:=f) (g:=g) a b).add (dotD c (f:=g) (g:=f) b a))

theorem normScalar (c : Coins m) (a : Scalar X) (b : Scalar Z)
    {I : Γ → N M} (i : Num A I) :
    Num A (fun z => norm c (X (I z)) (Z (I z))) :=
  let x := pointD c (Num.norm (V.last A))
  normD c (f:=fun z => X (I z)) (g:=fun z => Z (I z)) (a i.up x) (b i.up x)

theorem partW (c : Coins m) (u : Measured F) (p : LocalPred M P) (n : N M) :
    Window n (part c F P n) := by
  intro x y t
  have h (x) : Inside (fun i => term c F P i x) :=
    graph_exists (termD c u p (Num.norm (V.root M)) (RV.const x))
  apply sigma_eq (n:=n) (h x) (h y)
  intro i l
  apply cw
  split
  · exact t.mono (Sle.mpr l)
  exact t.mono (le_of_lt l)

theorem flatW (c : Coins m) (u : Measured F) (n : N M) : Window n (flat c F n) := by
  intro x y t
  have h (x) : Inside (fun i => cond c F i x) :=
    graph_exists (condD c u (Num.norm (V.root M)) (RV.const x))
  exact sigma_eq (n:=n) (h x) (h y) (fun i l => cw _ _ _ _ _ (t.mono (le_of_lt l)))

theorem past (c : Coins m) (u : Measured F) (v : Window c.width F)
    (a : Measured U) (w : Window i U) (b : Measured W₁) (z : Window i W₁)
    (t : i < c.width) :
    Orth c (cond c F (S i)) (cond c F i) U W₁ := by
  have y := drop_up c u v a (extend w (le_of_lt t)) i t (fun _ => w _ _ (flip_near _ _))
  have l := drop_up c u v b (extend z (le_of_lt t)) i t (fun _ => z _ _ (flip_near _ _))
  unfold Orth dot
  rw [y,l,comm]

def energy (c : Coins m) (F : Real M → N M) (P : N M → Prop) (n : N M) :=
  norm c (part c F P n) (flat c F n)
def increment (c : Coins m) (F : Real M → N M) (i : N M) :=
  norm c (cond c F (S i)) (cond c F i)
theorem energyD (c : Coins m) (u : Measured F) (p : LocalPred M P)
    {I : Γ → N M} (i : Num A I) : Num A (fun z => energy c F P (I z)) :=
  normScalar c (X:=part c F P) (Z:=flat c F) (partD c u p) (flatD c u) i
theorem energy0 (c : Coins m) (u : Measured F) (p : LocalPred M P) :
    energy c F P 0 = 0 := by
  have f : Scalar (cond c F) := fun i x => condD _ u i x
  rw [energy,part,flat,sum0 (termD c u p),sum0 f,norm_self]

theorem energyS (c : Coins m) (u : Measured F) (v : Window c.width F)
    (p : LocalPred M P) (h : i < c.width) :
    energy c F P (S i) =
    plus (energy c F P i) (if P i then increment c F i else 0) := by
  have f : Scalar (cond c F) := fun i x => condD _ u i x
  have a : Measured (part c F P i) := Scalar.row (partD c u p) _
  have b : Measured (flat c F i) := Scalar.row (flatD c u) _
  have o : Orth c (part c F P i) (flat c F i) (term c F P i) (cond c F i) := by
    by_cases t : P i
    · rw [term,ite_eq_left t]
      exact (past c u v a (partW c u p _) b (flatW c u _) h).sym
    rw [term,ite_eq_right t]
    rfl
  have g := orth_norm c a b (Scalar.row (termD c u p) i) (f.row i) o
  unfold part flat at g
  rw [energy,part,flat,sumS (termD c u p),sumS f,g]
  by_cases l : P i
  · rw [ite_eq_left l,term,ite_eq_left l]
    rfl
  rw [ite_eq_right l,term,ite_eq_right l,norm_self]
  rfl

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
