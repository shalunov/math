import RR.ModelResample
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

variable {w t : N M} {X Y : N M → N M → Real M}
variable {F : N M → Real M → Real M} {Z : Real M → Prop}

def LawsD (X : N M → N M → Real M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}, Num A i → Num A j → RV A (fun z => X (i z) (j z))

theorem LawsD.row (h : LawsD X) (i : N M) : RowsD (X i) :=
  fun j => h (Num.const i) j

theorem chooseD {U V : Γ → Real M} {B : Γ → Prop} (h : D A B) (u : RV A U) (v : RV A V)
    [DecidablePred B] : RV A (fun z => if B z then U z else V z) := by
  unfold RV
  simp only [apply_ite Real.v]
  exact IU823FO.V.ite h u.v v.v

theorem threshold_eq {L K : N M → Real M} (u : RowsD L) (v : RowsD K)
    (h : ∀ i, i < n → L i = K i) (t j : N M) : threshold n t j L = threshold n t j K := by
  apply Real.by_mem
  intro k
  have b : LocalPred M (fun i => bit (L i) k = 1) :=
    fun i => (bitD (u i) (Num.const _)).eq (Num.const _)
  have c : LocalPred M (fun i => bit (K i) k = 1) :=
    fun i => (bitD (v i) (Num.const _)).eq (Num.const _)
  have e : votes L n k = votes K n k :=
    anti (tally_mono b c fun i l => by rw [h i l];exact id)
      (tally_mono c b fun i l => by rw [h i l];exact id)
  rw [←bit_one,←bit_one,threshold_spec u,threshold_spec v,e]

namespace Grid
variable (g : Grid n w)

def observations (F : N M → Real M → Real M) (X : N M → N M → Real M)
    (s j : N M) := F j (X j (g.get s j))

theorem obsD (d : FamilyD M F) (x : LawsD X) : LawsD (g.observations F X) :=
  fun s j => d j (x j (g.getD s j))

def result (F : N M → Real M → Real M) (X : N M → N M → Real M) (t s j : N M) :=
  threshold n t j (g.observations F X s)

theorem resultD (d : FamilyD M F) (x : LawsD X) (t : N M) : LawsD (g.result F X t) := by
  intro Γ A S J s j
  exact thresholdD (B:=fun z => g.observations F X (S z)) (Num.const _) (Num.const _) j
    (g.obsD d x s.up (Num.norm (V.last _)))

def outside (F : N M → Real M → Real M) (X : N M → N M → Real M)
    (s i j : N M) (x : Real M) := F j (if j = i then x else X j (g.get s j))

theorem outsideD (d : FamilyD M F) (x : LawsD X) (s i : N M) :
    FamilyD M (g.outside F X s i) := fun j z => d j (chooseD (j.eq (Num.const i)) z
      (x j (g.getD (Num.const s) j)))

theorem outside_inc (h : Increasing F) (X : N M → N M → Real M) (s i : N M) :
    Increasing (g.outside F X s i) := by
  intro j x y q
  unfold outside
  by_cases e : j = i
  · rw [ite_eq_left e,ite_eq_left e]
    exact h _ _ _ q
  rw [ite_eq_right e,ite_eq_right e]
  exact fun _ => id

theorem outside_switch (F : N M → Real M → Real M) (X : N M → N M → Real M) (s i : N M) :
    Switch (g.outside F X s i) i n := by
  intro x y j _ q
  rw [outside,outside,ite_eq_right q,ite_eq_right q]

theorem at_other (d : FamilyD M F) (x : LawsD X) (y : LawsD Y)
    (same : ∀ j, j < n → j ≠ i → X j = Y j)
    (a : i < n) (v : s < volume w n) (u : k < w) (t j : N M) :
    g.result F Y t (g.set s i k) j =
      threshold n t j (fun l => g.outside F X s i l (Y i k)) := by
  apply threshold_eq (LawsD.row (g.obsD d y) _) (rows (g.outsideD d x s i) _)
  intro l r
  unfold observations outside
  by_cases e : l = i
  · subst l
    rw [ite_eq_left rfl,g.selected v a u]
  rw [ite_eq_right e,same l r e,g.other v r e u]

end Grid

end Lottery

end Listing
end RR.Internal
