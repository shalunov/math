import MartinLR.Grid.RootScore
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 365000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule
open RR.Internal.Cubical FirstJump.Minima.Internal
variable {K w X Z D Y A' : Real M}

/-- Schedule estimates stated directly on the full-order and
    first-row cuts. One effective word table works on every input
    tape. The price constant and observed lists are fixed before
    the threshold. The same threshold then works for every later
    tree and every later identifier, with no bound on root depth. -/
theorem bounds (h : MartinLR.Hyp.Full K)
    (m : RandomMinimum (join w X) Z)
    (above : TLe (join w X) A') (t : Computes (IU823FO.bit A') g)
    (random : MartinLof A' Z) (stream : MartinLof Y D) :
    ∃ e, (∀ d a, (∃ s, First (join w X) e d a s) ↔ a ≤ rank Z d) ∧
    ∀ f : Fn M, Reader.Positive w f →
    ∃ P : Weighted.Table M, Weighted.Effective w P ∧
      (∀ B, Weighted.Semimeasure (join w B) (fun n s => P (Cyl B n) s)) ∧
    ∀ (O : Observations Y) (C : N M), ∃ b, ∀ k, b ≤ S k →
      (∀ (T : Tree M) (ids : Fn M) (suffix : Real M),
        O.Raw T ids (join w X) Z D suffix e (S k) →
        Reader.Appears T X k f →
        (∀ i, i ≤ T.last → g (T.lengths i) = (T.row i).inspect) →
        T.Prices (fun n s => P (Cyl X n) s) C →
        ∀ n, 0 < n → ∀ c : Coins n,
          n*T.root < pow T.r * score c (Cut.mask K 0)
            (weighted T.last T.len (O.values ids D)) suffix) ∧
      ∀ suffix, pow (O.r (S k)) * score (O.clopen.cube (S k)) (Cut.mask K (S 0))
        (fun x => bit (O.clopen.hit (S k) (Cyl D (O.n (S k))) x)) suffix ≤
          pow (O.width (S k)) := by
  obtain ⟨e,p,est⟩ := schedule_estimates m above t random stream
  refine ⟨e,p,fun f u => ?_⟩
  obtain ⟨P,a,d,v⟩ := est f u
  refine ⟨P,a,d,fun O C => ?_⟩
  obtain ⟨b,w⟩ := v O.clopen C
  refine ⟨b,fun k l => ⟨?_,?_⟩⟩
  · intro T ids suffix data app obs prices n hn c
    have y := (w k l).1 (O.materialize T ids suffix) (O.data T data)
      ⟨app.lens,app.longer,app.size,app.wordDepth,app.replay⟩ obs prices
    exact O.root_score T data y K c hn
  intro suffix
  rw [O.theta_score h]
  exact (w k l).2
end Schedule

end MartinLR.Grid
