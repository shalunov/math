import RR.ModelJoint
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

open Reading
variable {U W r : Real M} {a' : Real M} {t l b : N M}
variable {B : Bi M} {G : Real M → Prop} {H : Real M → Real M}

def stageOr (W U : Real M) (n : N M) (x y : Real M) :=
  stage W 0 n x ∨ rect U n x y

theorem stageOrD {I : Γ → N M} {X Y : Γ → Real M}
    (n : Num A I) (x : RV A X) (y : RV A Y) :
    D A (fun z => stageOr W U (I z) (X z) (Y z)) :=
  (stageD (RV.const _) (Num.const _) n x).or (rectD (RV.const _) n x y)

theorem rect_cover (h : ∀ x, ¬OpenAt W 0 x → ∀ y, ∃ n, rect U n x y) (m : N M) :
    ∃ n, m ≤ n ∧ ∀ x, leftIn W n x → ∀ y, rect U n x y := by
  let F := fun n x => ∀ y, stageOr W U n x y
  have p : ChoiceDef M F := by
    intro Γ A I X n x
    apply D.allR
    exact stageOrD n.up x.up (RV.view (V.last _))
  have l (n) : Local n (F n) := fun x z v u y =>
    (u y).imp (stageL _ _ _ x z v) (rect_local v (fun _ _ => rfl))
  have q (n t) (g : n ≤ t) (x y) : stageOr W U n x y → stageOr W U t x y :=
    Or.imp (stage_mono g x) (rect_up g)
  have r (x) : ∃ n, F n x := by
    apply bounded_stage (P:=fun n y => stageOr W U n x y)
    · exact fun n y => stageOrD n (RV.const _) y
    · exact fun n y z v u => u.imp id (rect_local (fun _ _ => rfl) v)
    · exact fun _ _ v y => q _ _ v _ y
    intro y
    by_cases a : OpenAt W 0 x
    · obtain ⟨j,b⟩ := (covered _ _ _).mp a
      exact ⟨_,.inl b⟩
    obtain ⟨j,b⟩ := h x a y
    exact ⟨_,.inr b⟩
  obtain ⟨n,b⟩ := bounded_stage p l (fun _ _ t x v y => q _ _ t x y (v y)) r
  exact ⟨plus n m,leQ _ _,fun x v y => (q _ _ (leP _ m) _ _ (b x y)).resolve_left v⟩

theorem lower_closed (h : High B i x m)
    (q : ∀ z, ¬OpenAt W 0 z → ∀ y, ¬bit (B z y) i = 1) :
    Cut false W (precision i) x m := by
  obtain ⟨U,k,c,h⟩ := h
  obtain ⟨n,l,b⟩ := rect_cover (U:=U) (W:=W) (fun z r y => c z y (q z r y)) m
  have d := rect_lower (leftR W n) b x m
  have t := ll (stretch_mono (precision i) d) (no_slack (h n l))
  rw [stretch_swap] at t
  exact ⟨n,zle _,l,cancel_stretch t⟩

theorem lift_source (W : Real M) :
    ∃ U, (∀ x, OpenAt W 0 x → ∀ y, ∃ n, rect U n x y) ∧
      (∀ n x y, rect U n x y → stage W 0 n x) := by
  let t := Num.norm (V.root M)
  obtain ⟨U,h⟩ := mark_set (fun w _ => stage W 0 (lo w) (sample w))
    (stageD (RV.const _) (Num.const _) t.lo.lo (sampleD t.lo))
  have f (x y : Real M) (j : N M) :
      Mark U (Cyl x j) (Cyl y j) ↔ stage W 0 j x := by
    rw [h,show lo (Cyl x j) = j from lo_tab _ _]
    have q : Agree x (sample (Cyl x j)) j := agreeCyl (sample_mem _)
    exact ⟨stageL _ _ _ _ _ (fun i u => (q i u).symm),stageL _ _ _ _ _ q⟩
  refine ⟨U,?_,?_⟩
  · intro x v y
    obtain ⟨j,b⟩ := (covered _ _ _).mp v
    exact ⟨j,j,refl _,(f x y j).mpr b⟩
  rintro n x y ⟨j,l,p⟩
  exact stage_mono l x ((f x y j).mp p)

end Lottery

end Listing
end RR.Internal
