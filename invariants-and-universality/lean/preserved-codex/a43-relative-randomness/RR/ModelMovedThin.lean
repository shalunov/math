import RR.ModelVarDecay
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

variable {B : Real M → Prop} {d b : N M}

theorem moved_thin (r : Rays M) (h : Thin B (plus b d)) :
    Thin (fun x => ∃ i, i < pow d ∧ B (r.act i x)) b := by
  obtain ⟨E,z,p⟩ := h
  let P := fun n x => ∃ i, i < pow d ∧ stage E (plus b d) n (r.act i x)
  have a : ChoiceDef M P := by
    intro Γ A I X i x
    apply D.exN
    let j := Num.norm (V.last A)
    exact (j.lt (Num.const _)).and (stageD (RV.const _) (Num.const _) i.up (r.actD j x.up))
  have l : nested P := by
    rintro i j t x ⟨s,u,v⟩
    exact ⟨s,u,stage_mono t _ v⟩
  have o (n) : Overt (P n) := by
    obtain ⟨k,t⟩ := r.reaches_all (pow d) n
    have y : Local k (P n) := by
      rintro x y h ⟨s,u,v⟩
      exact ⟨s,u,r.pre_local (t s u) (stageL _ _ _) _ _ h v⟩
    exact y.overt
  have t (n) : Thin (P n) b := moved_sum r (stageR E (plus b d) n) (stageL _ _ _)
    ⟨E,z,fun x v => (covered _ _ _).mpr ⟨n,v⟩⟩
  apply (union_price a l o t).sub
  rintro x ⟨s,u,v⟩
  obtain ⟨n,t⟩ := (covered _ _ _).mp (p _ v)
  exact ⟨n,s,u,t⟩

open Path
theorem first_step (r : Rays M) (w n : N M) (x : Real M) :
    ∃ v, (∀ i, i < n → look v i = look w (S i)) ∧
      Path.act r.act w (S n) x = Path.act r.act v n (r.act (look w 0) x) := by
  let f := fun j => look w (S j)
  have u : Inside f := graph_exists (by unfold f;fw)
  let v := tab n f
  have e (i) (t : i < n) : look v i = look w (S i) := look_tab u t
  refine ⟨v,e,?_⟩
  apply D.ind (r:=fun j => j ≤ n → Path.act r.act w (S j) x =
    Path.act r.act v j (r.act (look w 0) x)) _ _ _ n (refl _)
  · let j := Num.norm (V.root M)
    exact (j.le (Num.const _)).imp (eqD (actD r.actD (Num.const _) j.s (RV.const _))
      (actD r.actD (Num.const _) j (RV.const _)))
  · intro _
    rw [actS r.actD,act0 r.actD,act0 r.actD]
  intro i ih h
  rw [actS r.actD,ih (le_of_lt (Sle.mp h)),actS r.actD v,e _ (Sle.mp h)]

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
