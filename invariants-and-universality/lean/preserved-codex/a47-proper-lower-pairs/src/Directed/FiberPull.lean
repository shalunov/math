import Directed.FiberPaid
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900

variable {g : Real M → Real M}

def readsOpen (g : Real M → Real M) (V : Real M) (n j : N M) (R : Real M) :=
  Thin (fun y => ¬stage V 0 j (decodeLaw (g R) y)) n

theorem readsOpenD (v : MapD g) (V : Real M) (n : N M) (i : Num A p) (r : RV A x) :
    D A (fun z => readsOpen g V n (p z) (x z)) := by
  apply coverD (Num.const n)
  exact (stageD (RV.const V) (Num.const 0) i.up.up
    (lawD (v r.up.up) (RV.view (IU823FO.V.last _)))).neg

theorem readsOpen_mono (h : j ≤ k) (r : readsOpen g V n j X) : readsOpen g V n k X :=
  Thin.sub r fun _ p q => p (stage_mono h _ q)

theorem open_pull (ad : AD M) (h : Frame σ f) (v : MapD g) (V : Real M) :
    AE (fun x => certified σ f (σ x) (g (σ x)) →
      law (decodeLaw (g (σ x))) (OpenAt V 0) → OpenAt V 0 x) := by
  intro n
  let b := S (S (S (S (S n))))
  let L := fun j x => law (decodeLaw (g (σ x))) (OpenAt V 0) → readsOpen g V b j (σ x)
  have d : ChoiceDef M L := by
    intro Γ A _ _ j x
    apply D.imp _ (readsOpenD v V b j (h.map x))
    apply aeD
    exact openR V 0 (lawD (v (h.map x.up.up.up)) (RV.view (IU823FO.V.last _)))
  have m : nested L := fun i _ t r => readsOpen_mono i (t r)
  have z (x) : ∃ i, L i x := by
    by_cases a : law (decodeLaw (g (σ x))) (OpenAt V 0)
    · obtain ⟨j,r⟩ := law_stage ad (fun y => lawD (RV.const _) y) a b
      exact ⟨j,fun _ => r⟩
    exact ⟨0,fun p => (a p).elim⟩
  obtain ⟨j,s⟩ := eventual_all ad d m z (S n)
  let G := fun X => certified σ f X (g X) ∧ readsOpen g V b j X
  have c : Region M G := fun x =>
    (certifiedD h x (v x)).and (readsOpenD v V b (Num.const _) x)
  have a := thin_section (g:=g) (n:=S n) ad h (E:=fun x => ¬stage V 0 j x)
    (fun x => (stageR V 0 j x).neg) (stageL V 0 j).neg c (fun _ => id)
  apply (s.either a).sub
  intro x u
  apply or_iff_not_imp_left.mpr
  intro q
  obtain ⟨l,p⟩ := not_imp.mp u
  obtain ⟨r,t⟩ := not_imp.mp p
  exact ⟨⟨l,not_not.mp q r⟩,fun e => t (stage_open _ e)⟩

end Game

end Observation

end Directed
