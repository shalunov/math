import FirstJump.Internal.Estimates.Direct

/-! Uniform separation on a neighbourhood, on the actual Majorants grid. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Coding.Internal RR.Internal.Reading
variable {H : N M → Real M → N M → Fn M}
variable {T Z : Real M → Real M} {t : Frame M} {q : Selector M}
  {n d k : N M} {x : Real M} {a : Dyad M}
open RR.Internal.Cubical FirstJump.Scalar.Internal FirstJump.Majorants.Internal
variable {G : Real M → Fn M} {β : Real M → Real M} {row lev : Fn M}
  {E X Y W : Real M} {ℓ : N M}

theorem local_joint (x : Strip ℓ X) (w : Strip ℓ W)
    (h : Scalar.Internal.Separated X W ∨ Scalar.Internal.Separated W X) :
    ∃ b a, ∀ Y, Agree X Y b → Strip ℓ Y → Joint (action Y) (action W) a := by
  have ix := strip_interior x
  have iw := strip_interior w
  obtain ⟨n,s⟩ := positive_depth ix iw h
  have e : ∃ i, ∀ Y, Agree X Y i →
      Scalar.Internal.Separated Y W ∨ Scalar.Internal.Separated W Y := by
    rcases h with ⟨i,g⟩|⟨i,g⟩
    · exact ⟨i,fun Y v => .inl ⟨i,by rw [←rank_agree v];exact g⟩⟩
    exact ⟨i,fun Y v => .inr ⟨i,by rw [←rank_agree v];exact g⟩⟩
  obtain ⟨i,r⟩ := e
  refine ⟨plus n i,determinantCost n,fun Y t y =>
    scalar_joint (strip_interior y) iw (r Y (t.mono (leQ _ _))) ?_⟩
  unfold absDet
  rw [←rank_agree (t.mono (leP _ _))]
  exact s

theorem separated_grid (ad : AD M) (gdef : L2.Graph G) (cont : L2.Continuous G)
    (r : Inside row) (idx : ∀ n, lev (row n) = n)
    (s : ∀ x, Majorants.Internal.Family E lev (β x) (G x)) (x : Strip ℓ X) (w : Strip ℓ W)
    (h : Scalar.Internal.Separated X W ∨ Scalar.Internal.Separated W X) (k : N M) :
    ∃ b N₀ D₀, ∀ n, N₀ ≤ n → ∀ j, D₀ ≤ j →
    Later fun p => ∀ t : Frame M, t.level = p →
      ∀ Y, Agree X Y b → Strip ℓ Y → ∀ z q, t.Legal (action Y) q →
      q.Matches (action W) → t.mean (L2.grid G row) n z q j ≤ Dyad.unit k := by
  have a := L2.grid_majorant ad gdef cont r idx s
  obtain ⟨b,c,u⟩ := local_joint x w h
  refine ⟨b,levelCut c (L2.grid G row) k,startDepth (driftPrice c) k,fun n v j t => ?_⟩
  exact (direct_separation a c k n v j t).map
    fun p e f i Y d y => e f i _ _ (u Y d y)

end FirstJump.Internal.Estimates
