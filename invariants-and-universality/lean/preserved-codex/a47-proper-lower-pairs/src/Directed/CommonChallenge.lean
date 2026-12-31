import Directed.CommonWin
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

def confined (f : Fn M) (V : Real M) (i s p : N M) :=
  legal i p ∧ (offered p (moveII f i s p) → ∀ y, Shift.panel (moveII f i s p) y → OpenAt V 0 y)

def petition (f : Fn M) (V : Real M) (i s : N M) :=
  minim (confined f V i s)

theorem confinedD (h : Inside f) (V : Real M) (i : Num A p) (s : Num A q) (a : Num A r) :
    D A (fun z => confined f V (p z) (q z) (r z)) := by
  let t := (FnV.fixed h).call ((i.cp s).cp a)
  apply (legalD i a).and
  apply (offeredD a t).imp
  apply allR
  let y := RV.view (IU823FO.V.last A)
  exact (panelD t.up y).imp (openR V 0 y)

theorem petitionD (h : Inside f) (V : Real M) (i : Num A p) (s : Num A q) :
    Num A (fun z => petition f V (p z) (q z)) :=
  minD (P:=fun z => confined f V (p z) (q z)) (confinedD h V i.up s.up (Num.norm (IU823FO.V.last _)))

theorem law_stage (ad : AD M) (d : MapD σ) (e : law σ (OpenAt V 0)) (k : N M) :
    ∃ n, Thin (fun x => ¬stage V 0 n (σ x)) k := by
  let L₀ := fun i x => OpenAt V 0 (σ x) → stage V 0 i (σ x)
  have v : ChoiceDef M L₀ := fun i x =>
    (openR _ _ (d x)).imp (stageD (RV.const _) (Num.const _) i (d x))
  have z (x) : ∃ i, L₀ i x := by
    by_cases a : OpenAt V 0 (σ x)
    · obtain ⟨n,v⟩ := (IU821FO.covered _ _ _).mp a
      exact ⟨n,fun _ => v⟩
    exact ⟨0,fun t => (a t).elim⟩
  obtain ⟨n,p⟩ := eventual_all ad v
    (fun l x t w => stage_mono l _ (t w)) z (S k)
  exact ⟨n,((e (S k)).either p).sub fun _ a => or_iff_not_imp_left.mpr
    fun b t => a (t (not_not.mp b))⟩

theorem petition_ok (ad : AD M) (h : Inside f) (r : ∀ j, responseLaw f j (entry M I j))
    (v : law (blended M I) (OpenAt V 0)) (i s : N M) :
    confined f V i s (petition f V i s) := by
  apply (min_spec (P:=confined f V i s)
    (fun a => confinedD h V (Num.const _) (Num.const _) a) ?_).1
  let j := cp i s
  obtain ⟨n,l⟩ := law_stage ad (σ:=decodeLaw (entry M I j)) (fun x => lawD (RV.const _) x)
    (blended_at ad (openR _ _) v j) (S (S (S (S (lo j)))))
  obtain ⟨t,b⟩ := encode (stageR V 0 n) (stageL V 0 n)
  have q := r j t (l.sub fun _ z e => z ((b _).mpr e))
  simp only [j,lo_cp,hi_cp] at q
  obtain ⟨a,u,w⟩ := q
  exact ⟨a,u,fun p y e => stage_open y ((b y).mp ((w p) ▸ e))⟩

end Game

end Observation

end Directed
