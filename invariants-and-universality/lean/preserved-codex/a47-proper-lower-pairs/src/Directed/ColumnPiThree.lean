import Directed.ColumnChange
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

theorem third_level (p : Presented X E) (d : Stages X T₀) :
    ∃ D, Stages X D ∧ ∀ V, PiThree D V ↔ E V ∧ ∀ i, ¬lim (byIndex T₀ i) V := by
  obtain ⟨G,a,b⟩ := p
  let H j t V := T₀ (cp (lo j) (lo (hi j))) t V ∨
    (hi (hi j) ≤ t ∧ ¬G (lo j) (hi (hi j)) V)
  have s : Stages X H := by
    constructor
    · rintro _ _ _ _ g (w|⟨l,v⟩)
      · exact .inl (d.localAt _ _ _ _ g w)
      exact .inr ⟨l,fun y => v (a.localAt _ _ _ _ (flip (g.mono l)) y)⟩
    · rintro _ _ _ g _ (w|⟨l,v⟩)
      · exact .inl (d.grow _ _ _ g _ w)
      exact .inr ⟨ll l g,v⟩
    have f := d.check (ident.left.left.pair ident.left.right.left) ident.right.left ident.right.right
    have q := (Check.le (ident (o:=bit X)).left.right.right ident.right.left).both
      (a.check ident.left.left ident.left.right.right ident.right.right).neg
    apply (f.neg.both q.neg).neg.congr
    intro i
    exact ⟨fun y => or_iff_not_imp_left.mpr fun z => not_not.mp (fun w => y ⟨z,w⟩),
      fun y z => y.elim z.1 z.2⟩
  refine ⟨H,s,fun V => ?_⟩
  rw [← b]
  constructor
  · intro v
    constructor
    · intro i
      obtain ⟨j,t⟩ := v i
      simp only [H,lo_cp,hi_cp] at t
      exact ⟨hi j,not_not.mp fun h => t _ (.inr ⟨refl _,h⟩)⟩
    intro i w
    obtain ⟨j,t⟩ := v i
    obtain ⟨n,z⟩ := w (lo j)
    simp only [H,lo_cp,hi_cp] at t
    exact t n (.inl z)
  rintro ⟨v,h⟩ i
  obtain ⟨j,u⟩ := Classical.not_forall.mp (h i)
  obtain ⟨t,l⟩ := v i
  refine ⟨cp j t,?_⟩
  simp only [H,lo_cp,hi_cp]
  exact fun n r => r.elim (fun a => u ⟨n,a⟩) fun a => a.2 l

theorem pulled_columns (p : TLe P X) (e : N M) (h : feePC X σ) :
    ∃ D, Stages X D ∧ ∀ i V, lim (byIndex D i) V ↔
      ∃ Y, Implements (feed X P V) e (bit Y) ∧
        lim (byIndex (jointSignal X σ) i) (join (fstTape V) Y) := by
  obtain ⟨D₁,d,t⟩ := change_columns (pair_scan X) (jointSignal_stages h)
  obtain ⟨D,u,v⟩ := attach_columns e (feed_scan p) d
  refine ⟨D,u,fun i V => ?_⟩
  rw [v]
  apply exists_congr
  intro Y
  apply and_congr_right'
  apply forall_congr'
  intro j
  simpa only [byIndex,viewPair,fst_join,snd_join] using t (cp i j) (join V Y)

end Game

end Observation

end Directed
