import FirstJump.Internal.Shifted.Fair
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open RR.Internal.Chart RR.Internal.Consumer Computes
variable {B b X Y r s t a c m : Real M} {n v k₀ : N M}


open Listing.Lottery.Shift
variable {F : Real M → M.obj} {V W : Real M}

theorem subset_budget (w : Budget W) (u : ∀ n t, OpenAt V n t → OpenAt W n t) :
    Budget V := by
  intro n k
  apply clopen_price (stageR V n k) (stageL V n k)
  obtain ⟨U,p⟩ := mark_set (fun _ y => Mark W n y)
    (markD (RV.const _) (Num.const _) (Num.norm (IU823FO.V.root M)).hi)
  refine ⟨U,(bound_iff _ _).mpr ?_,fun t h => ?_⟩
  · intro m
    have e : Hit U (S n) m = Hit W n m := by funext v; simp only [Hit,p]
    rw [charge,e];exact w n m
  obtain ⟨z,v,l⟩ := u n t (stage_open t h)
  exact ⟨z,(p _ _).mpr v,l⟩

theorem strict_cone (ad : AD M) (f : DegreeMap F)
    (u : OnCone (Minima.Internal.At F TLe))
    (c : Cofinal (fun x => F x ≠ degree x)) : OnCone (Raises F) := by
  have z := cone_of_cofinal ad (fun x => F x ≠ degree x)
    (fun h => ((f.1.graph h).eq (V.degree h)).neg)
    (fun _ _ e a b => a ((f.2.2 _ _ e).trans (b.trans e.symm))) c
  obtain ⟨b,g⟩ := u
  obtain ⟨a,h⟩ := z
  refine ⟨join b a,fun x l => ?_⟩
  obtain ⟨r,d,t⟩ := g x ((join_l _ _).trans l)
  exact ⟨r,d,t,fun v => h x ((join_r _ _).trans l) (d.trans ((degree_eq _ _).mpr ⟨v,t⟩))⟩

end FirstJump.Internal.Shifted
