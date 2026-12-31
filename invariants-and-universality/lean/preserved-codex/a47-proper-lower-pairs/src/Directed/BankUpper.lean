import Directed.BankPrefix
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
open LeastPredecessor.Internal IU8114.Finite FirstJump.Minima.Internal _root_.Edge
variable {T₀ : N M → N M → Real M → Prop}

theorem cap_of_firstCap (ad : AD M) (d : Stages X T₀) (q : Inside f) (u : bankSpec U T₀ f)
    (z : ∀ i, _root_.Edge.cheap T₀ (f i) (S i))
    (p : firstCap T₀ (IU823FO.tab k f) k n) : Cap U k (S n) := by
  intro t
  let L := priorRows T₀ (IU823FO.tab k f) t
  let H Y := stage U 0 t Y ∧ ¬L Y
  have a : Region M L := priorRowsR d _ _
  have l : Local t L := (priorRows_stage d).localAt _ _
  have b : Region M H := fun x => (stageR _ _ _ x).and (a x).neg
  have g : Local t H := fun _ _ e h =>
    ⟨stageL _ _ _ _ _ e h.1,fun v => h.2 (l _ _ (flip e) v)⟩
  have m : Thin H (S k) := by
    apply (bank_tail ad d q z k).sub
    rintro Z ⟨y,h⟩
    obtain ⟨i,_,v⟩ := (u _ _).mp y
    rcases total k i with e|e
    · exact ⟨i,e,_,v⟩
    exact (h ⟨i,by rwa [lo_tab],by rwa [look_tab q e]⟩).elim
  have c : stretch (size H t) k ≤ pow t :=
    clopen_price b g ((m.either m).sub fun _ v => Or.inl v)
  have h : charge U 0 t ≤ plus (size L t) (size H t) := by
    apply union_count (hit_count _ _ _) (size_card a _) (size_card b _) (slice_local a _)
      (slice_local b _)
    rintro w ⟨x,rfl,s⟩
    by_cases e : L x
    · exact .inl ⟨x,rfl,e⟩
    exact .inr ⟨x,rfl,s,e⟩
  apply ll (stretch_mono k h)
  rw [show S n = plus n 1 by rw [show (1 : N M) = S 0 from rfl,ps,p0],stretch_add,stretch_add]
  exact sum_mono (p t) c

theorem smaller_cap (h : ¬∃ t, Reaches U 0 k n t) : Cap U k n := by
  intro t
  exact (total _ _).resolve_right fun l => h ⟨t,le_of_lt l⟩

theorem cap_scale (h : Cap U k n) (l : stretch n m ≤ stretch i k) : Cap U m i := by
  intro t
  apply cancel_stretch (n:=k)
  rw [stretch_swap,stretch_swap i]
  have e := stretch_mono m (h t)
  rw [stretch_swap n] at e
  exact ll e (stretch_mono t l)

end Game

end Observation

end Directed
