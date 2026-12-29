import RR.ModelProduction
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

variable {P : N M → Prop} {b' : Real M}

def fill (P : N M → Prop) (x y : Real M) :=
  tape (fun j => if P j then bit x j else bit y j)

theorem fillD {X Y : Γ → Real M} (p : LocalPred M P) (v : RV A X) (u : RV A Y) :
    RV A (fun z => fill P (X z) (Y z)) :=
  let i := Num.norm (V.last A)
  FnV.tape (Num.cond (p i) (bitD v.up i) (bitD u.up i))

theorem fill_bit (p : LocalPred M P) (x y : Real M) (i : N M) :
    bit (fill P x y) i = if P i then bit x i else bit y i := by
  let j := Num.norm (V.root M)
  have h : Inside (fun j => if P j then bit x j else bit y j) :=
    graph_exists (Num.cond (p j) (bitD (RV.const _) j) (bitD (RV.const _) j))
  rw [fill,h.bit_tape]
  split <;> rw [bit_bool]

def Cell (P : N M → Prop) (x y : Real M) :=
  ∀ i, P i → bit x i = bit y i

theorem cellR (p : LocalPred M P) (x : Real M) : Region M (Cell P x) := by
  intro Γ A Y y
  apply D.allN
  let i := Num.norm (V.last A)
  exact (p i).imp ((bitD (RV.const _) i).eq (bitD y.up i))

theorem cast_in (p : LocalPred M P) (b' : Real M) (n : N M) :
    Inside (fun z => Cyl (fill P b' (sample z)) n) :=
  graph_exists (cylD (fillD p (RV.const _) (sampleD (Num.norm (V.root M)))) (Num.const n))

theorem patch_cyl (p : LocalPred M P) (b' x : Real M) (n : N M) :
    Cyl (fill P b' (sample (Cyl x n))) n = Cyl (fill P b' x) n := by
  apply cyl_eq
  intro i t
  rw [fill_bit p,fill_bit p]
  split
  · rfl
  exact (agreeCyl (sample_mem _) _ t).symm

theorem fill_mem (p : LocalPred M P) (x y : Real M) : Cell P x (fill P x y) :=
  fun i h => by rw [fill_bit p,ite_eq_left h]

theorem fill_back (p : LocalPred M P) (h : Cell P x y) (z : Real M) :
    fill P x (fill P z y) = y := by
  apply Real.by_bit
  intro j
  rw [fill_bit p,fill_bit p]
  split
  · rename_i e; exact h j e
  rfl

theorem cell_le (p : LocalPred M P) (x y : Real M) (n : N M) :
    size (Cell P x) n ≤ size (Cell P y) n := by
  apply (size_card (cellR p x) n).le (size_card (cellR p y) n) (cast_in p y n)
  · rintro _ ⟨v,rfl,_⟩
    exact ⟨_,rfl,fill_mem p _ _⟩
  rintro _ _ ⟨a,rfl,h⟩ ⟨b,rfl,q⟩ e
  rw [patch_cyl p,patch_cyl p] at e
  have t := congrArg (fun u => Cyl (fill P x (sample u)) n) e
  rwa [patch_cyl p,patch_cyl p,fill_back p h,fill_back p q] at t

theorem cell_eq (p : LocalPred M P) (x y : Real M) (n : N M) :
    size (Cell P x) n = size (Cell P y) n := anti (cell_le p _ _ _) (cell_le p _ _ _)

end Lottery

end Listing
end RR.Internal
