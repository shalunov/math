import Directed.TestEscape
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
variable {ρ : Real M → Real M → Prop}
variable {φ ψ : Real M → Real M}

theorem global_fees (s : MapD σ) : OnCone (fun X => feePC X σ) := by
  let i := Num.norm (IU823FO.V.root M)
  obtain ⟨B,b⟩ := mark_set (feeOK σ) (feeOKD s i.lo i.hi)
  refine ⟨B,fun X l => ?_⟩
  apply (Check.eq (Computes.ap l (ident.left.pair ident.right)) (kon 1)).congr
  exact fun j => bit_one.trans (b _ _)

theorem entry_bound (M : Model.{u}) (I : M.obj) :
    ∃ B, ∀ k, TLe (entry M I k) B := by
  let i := Num.norm (IU823FO.V.root M)
  obtain ⟨B,b⟩ := mark_set (fun k j => M.mem j.v (entry M I k).v)
    (i.hi.v.mem (entryD (IU823FO.V.const _) i.lo).v)
  refine ⟨B,fun k => ?_⟩
  apply (Computes.ap (TLe.refl B) ((kon k).pair ident)).cong
  intro j
  have e : M.mem (cp k j).v B.v ↔ M.mem j.v (entry M I k).v := b _ _
  simp only [IU823FO.bit,e]

def taggedFee (μ : Real M → Real M → Real M) (i : N M) (R : Real M) :=
  feeOK (μ R) (lo (lo i)) (hi (lo i)) ↔ hi i = 1

def chartOK (μ : Real M → Real M → Real M) (k : N M) (B : Real M) :=
  Thin (OpenAt (fstTape B) 0) k ∧ ∀ R, ¬OpenAt (fstTape B) 0 R →
    ∀ i, taggedFee μ i R ↔ OpenAt (sndTape B) i R

theorem taggedFeeD (s : Sampler μ) : ChoiceDef M (taggedFee μ) := by
  intro Γ A _ _ i r
  apply IU823FO.D.iff _ (i.hi.eq (Num.const _))
  unfold feeOK
  apply coverD (i.lo.lo.s.add i.lo.lo.s)
  exact panelD i.lo.hi.up.up (s r.up.up (RV.view (IU823FO.V.last _)))

theorem chartOKD (s : Sampler μ) : ChoiceDef M (chartOK μ) := by
  intro Γ A _ _ k b
  unfold chartOK
  apply IU823FO.D.and (coverD k (openD (fstD b).up.up (Num.const _) (RV.view (IU823FO.V.last _))))
  apply IU823FO.D.allR
  let y := RV.view (IU823FO.V.last A)
  apply (openD (fstD b).up (Num.const _) y).neg.imp
  apply IU823FO.D.allN
  let i := Num.norm (IU823FO.V.last A.up)
  exact (taggedFeeD s i y.up).iff (openD (sndD b).up.up i y.up)

theorem price_charts (ad : AD M) (s : Sampler μ) :
    ∃ B, ∀ k, ∃ U C, TLe U B ∧ TLe C B ∧ Thin (OpenAt U 0) k ∧
      ∀ R, ¬OpenAt U 0 R → ∀ i, taggedFee μ i R ↔ OpenAt C i R := by
  have g (k) : ∃ A, chartOK μ k A := by
    obtain ⟨U,C,u,c⟩ := open_rows ad (taggedFeeD s) k
    exact ⟨join U C,by rw [chartOK,fst_join,snd_join]; exact ⟨u,c⟩⟩
  obtain ⟨I,h⟩ := real_choice ad (chartOKD s) g
  obtain ⟨B,d⟩ := entry_bound M I
  refine ⟨B,fun k => ?_⟩
  obtain ⟨U,C,t⟩ := join_surj (entry M I k)
  have v := d k
  have c := h k
  rw [t] at v c
  rw [chartOK,fst_join,snd_join] at c
  exact ⟨U,C,(join_l _ _).trans v,(join_r _ _).trans v,c⟩

end Game

end Observation

end Directed
