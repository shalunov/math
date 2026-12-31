import MartinLR.Grid.Series
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 355000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Walk
open Computes RR.Internal.Cubical MartinLR.Hyp FirstJump.Minima.Internal
variable {o R F d' : Fn M} {K U Z w Y : Real M} {e : N M}

theorem ends_all (h : Full K) (q : (machine K Z d' (leaf f g)).Effective o)
    (v : (machine K Z d' (leaf f g)).Correct K)
    (u : Computes o F) (r : Computes o R)
    (a : ∀ c x, (machine K Z d' (leaf f g)).Reaches (visit c x 0) (done (F (cp c x)) 0))
    (i : N M) : Ends Z (recent (series F R i)) := by
  apply D.ind (r:=fun i => Ends Z (recent (series F R i))) _ _ _ i
  · exact endsD Z (recentD ((FnV.fixed (seriesPC u r).1).call (Num.norm (V.root M))))
  · rw [series_zero u r];exact origin_ends _
  intro j ih
  rw [series_s u r,cycle,recent_finish]
  exact final_leaf h q v (root_ends ih _) (a _ _)

/-- The same program evaluates the successive trees at every index
    of the model. The tree at index i is tree S i of the manuscript.
    Its first call starts in the last leaf of the preceding tree. -/
theorem deterministic (h : Full K) (a : TLe K w) (c : TLe (Cut.table K) w)
    (b : TLe w Y) (u : TLe U Y) (z : TLe Z Y)
    (cut : ∀ d i, (∃ s, First U e d i s) ↔ i ≤ rank Z d)
    (v : Computes (IU823FO.bit Y) g) :
    ∃ f d R F : Fn M, Computes (IU823FO.bit Y) f ∧ Guarded U Z e f ∧
    Computes (IU823FO.bit w) d ∧ (machine K Z d (leaf f g)).Correct K ∧
    Computes (IU823FO.bit Y) R ∧ (∀ i, RootExponent (S i) (R i)) ∧
    Computes (IU823FO.bit Y) F ∧ Computes (IU823FO.bit Y) (series F R) ∧
    series F R 0 = origin M ∧
    ∀ i, let x := series F R i
         let n := root (R i) x
         let j := prepare (R i) x
         let y := F (cp n j)
         Ends Z n ∧
         (machine K Z d (leaf f g)).Reaches (visit n j 0) (done y 0) ∧
         Ends Z (recent y) ∧ series F R (S i) = finish i y ∧
         (∀ r, saved r (series F R (S i)) ↔ saved r y ∨ i = r) := by
  obtain ⟨f,l,y⟩ := lookup u z cut
  obtain ⟨d,t,p,F,q,j⟩ := evaluator h a c b z (leafPC l v)
  obtain ⟨R,r,w⟩ := exponentPC (IU823FO.bit Y)
  have s := ready a b z t (leafPC l v)
  refine ⟨f,d,R,F,l,y,t,p,r,w,q,seriesPC q r,series_zero q r,fun i => ?_⟩
  have x := root_ends (ends_all h s p q r j i) (R i)
  refine ⟨x,j _ _,final_leaf h s p x (j _ _),series_s q r i,fun m => ?_⟩
  rw [series_s q r,cycle,reserved]
end Schedule.Walk

namespace Schedule
open Computes RR.Internal.Cubical MartinLR.Hyp FirstJump.Minima.Internal
variable {K w X Z D Y A' : Real M} {support : Fn M}

/-- Two checked consumers of a common crossing index. The first is
    the actual report traversal. The second is the quantitative
    estimate on positive histories and effective clopen lists. -/
theorem evaluate (h : Full K) (a : TLe K w) (c : TLe (Cut.table K) w)
    (u : TLe (join w X) Y) (z : TLe Z Y)
    (v : Computes (IU823FO.bit Y) support)
    (m : RandomMinimum (join w X) Z)
    (above : TLe (join w X) A') (t : Computes (IU823FO.bit A') g)
    (random : MartinLof A' Z) (stream : MartinLof Y D) :
    ∃ e, (∀ d b, (∃ s, First (join w X) e d b s) ↔ b ≤ rank Z d) ∧
    (∃ f d R F : Fn M, Computes (IU823FO.bit Y) f ∧ Walk.Guarded (join w X) Z e f ∧
      Computes (IU823FO.bit w) d ∧ (Walk.machine K Z d (Walk.leaf f support)).Correct K ∧
      Computes (IU823FO.bit Y) R ∧ (∀ i, RootExponent (S i) (R i)) ∧
      Computes (IU823FO.bit Y) F ∧ Computes (IU823FO.bit Y) (Walk.series F R) ∧
      Walk.series F R 0 = Walk.origin M ∧
      ∀ i, let x := Walk.series F R i
           let n := Walk.root (R i) x
           let j := Walk.prepare (R i) x
           let y := F (cp n j)
           Walk.Ends Z n ∧
           (Walk.machine K Z d (Walk.leaf f support)).Reaches
             (Walk.visit n j 0) (Walk.done y 0) ∧
           Walk.Ends Z (Walk.recent y) ∧ Walk.series F R (S i) = Walk.finish i y ∧
           (∀ r, Walk.saved r (Walk.series F R (S i)) ↔ Walk.saved r y ∨ i = r)) ∧
    ∀ f : Fn M, Reader.Positive w f →
    ∃ P : Weighted.Table M, Weighted.Effective w P ∧
      (∀ Y, Weighted.Semimeasure (join w Y) (fun n s => P (Cyl Y n) s)) ∧
    ∀ L : Clopen Y, ∀ C : N M, ∃ b, ∀ k, b ≤ S k →
      (∀ T : Tree M, T.Data (join w X) Z D e (S k) →
        Reader.Appears T X k f →
        (∀ i, i ≤ T.last → g (T.lengths i) = (T.row i).inspect) →
        T.Prices (fun n s => P (Cyl X n) s) C → T.Fails D) ∧
      pow (L.r (S k))*L.score D (S k) ≤ pow (L.width (S k)) := by
  obtain ⟨e,p,y⟩ := schedule_estimates m above t random stream
  exact ⟨e,p,Walk.deterministic h a c ((join_l w X).trans u) u z p v,y⟩
end Schedule

end MartinLR.Grid
