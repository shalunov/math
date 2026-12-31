import Directed.ForcedBits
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

namespace Binary
open Predictor Tensor RR.Internal.Reading
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ c₁ c₂ : N M}
variable {P₁ P₂ : Track M} {D₀ : Real M → Prop} {Φ : Real M → Real M}
variable {τ : N M → Real M → N M} {S₀ : N M → Real M → Real M}
open PrefixGap
variable {g : Fn M}

variable {L H₀ : N M → Prop}

theorem forced_null (a : LocalPred M L) (b : LocalPred M H₀)
    (z : ∀ n, ∃ j, n ≤ j ∧ L j) :
    AE (fun x => ¬∀ i, L i → (bit x i = 1 ↔ H₀ i)) := by
  intro e
  have p (k) : Region M (passes L H₀ k) := fun x => passesD a b (Num.const _) x
  have w (n : N M) : ∃ m, Thin (passes L H₀ m) n := by
    apply IU823FO.D.ind (r:=fun n => ∃ m, Thin (passes L H₀ m) n) _ _ _ n
    · apply IU823FO.D.exN
      let m := Num.norm (V.last (base M))
      exact coverD (F:=fun z => passes L H₀ (asN M z.2)) (Num.norm (V.root M)).up
        (passesD a b m.up.up (RV.view (V.last _)))
    · refine ⟨0,Reading.clopen_thin (p 0) (passesL _ _ 0) ?_⟩
      rw [stretch_zero]
      exact size_le (p _) _
    intro n h
    obtain ⟨m,q⟩ := h
    obtain ⟨i,l,v⟩ := z m
    exact ⟨_,passes_cut a b v l q⟩
  obtain ⟨m,q⟩ := w e
  exact q.sub fun x u i _ => not_not.mp u i

def stops (P : Track M) (r : N M) := ∃ m, ∀ i, m ≤ i → ¬event P r i

theorem eventD (P : Track M) (r : N M) : LocalPred M (event P r) := by
  intro Γ A I i
  have t := (FnV.fixed (residuePC (o:=Null M) ident).1).call i.s
  exact (t.eq (Num.const _)).and ((hardD P i.s).and (hardD P i.s.s).neg)

theorem no_forecast (ad : AD M) (P Q : Track M) (r : N M) :
    AE (fun x => forecast P Q r x → stops P r) := by
  by_cases v : stops P r
  · exact certain fun _ _ => v
  let T := fun m x => ¬∀ i, (m ≤ i ∧ event P r i) → (bit x i = 1 ↔ ¬hard Q (S i))
  have d : ChoiceDef M T := by
    intro Γ A _ _ m x
    apply IU823FO.D.neg
    apply IU823FO.D.allN
    let i := Num.norm (V.last A)
    exact ((m.up.le i).and (eventD P r i)).imp
      (((bitD x.up i).eq (Num.const _)).iff (hardD Q i.s).neg)
  have y (m) : AE (T m) := by
    apply forced_null (L:=fun i => m ≤ i ∧ event P r i) (H₀:=fun i => ¬hard Q (S i))
      (fun i => ((Num.const _).le i).and (eventD P r i)) (fun i => (hardD Q i.s).neg)
    intro n
    apply Classical.byContradiction
    intro w
    exact v ⟨plus n m,fun i u b => w ⟨i,ll (leP _ _) u,ll (leQ _ _) u,b⟩⟩
  apply (all_fair ad d y).mono
  rintro x u ⟨m,w⟩
  exact (u m fun i e => w i e.1 e.2).elim

end Binary

end Directed
