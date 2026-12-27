import DDReverse

/-! Exact reflected action supplies the full crop, with the actual
opposite site as the successful position. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Descent.Dual
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open DualGauge
variable (T : Trees) {n t : ℕ} {a : Angle} {s : Pos} (B : Channel.Bank n a s)

theorem local_full (ht : t+1 ≤ B.F.r) {j k : B.Out}
    (h : agrees T B ht j k 1) (i : Fin (t+1)) (c : B.Cell)
    {P : B.Col → B.Col → Prop}
    (hp : ∀ x : B.Time, P (finProdFinEquiv (c,x)) (finProdFinEquiv (c.rev,x.rev))) :
    localScore T B j k c (i.castLE (ht.trans (Nat.le_succ _))) P := by
  refine all_hits B (d:=c.rev) hp ?_
  intro x
  have hx := h (finProdFinEquiv (c,x)) i
  rw [toggle_one,rev_pair,DualGauge.at_cell,DualGauge.at_cell] at hx
  rw [Channel.Bank.topAt,Channel.Bank.topAt,B.field,B.field] at hx
  exact Fin.ext hx.symm

theorem evidence_full (ht : t+1 ≤ B.F.r) (hw : 3 ≤ B.F.groups.val)
    {j k : B.Out} (h : agrees T B ht j k 1) {P : B.Col → B.Col → Prop}
    (hp : ∀ x, P x x.rev) : evidence T B ht j k P := by
  obtain ⟨c,hc⟩ := switch_surj B hw false
  obtain ⟨d,hd⟩ := switch_surj B hw true
  refine ⟨fun i => ⟨c,hc,local_full T B ht h i c (fun _ => trivial)⟩,
    ⟨d,hd,local_full T B ht h (Fin.last t) d (fun _ => trivial)⟩,?_⟩
  let u : B.Cell := ⟨0,B.cells_pos⟩
  refine ⟨u,local_full T B ht h (Fin.last t) u ?_⟩
  intro x
  have h₁ (z : B.Cell) (w : B.Time) : (finProdFinEquiv (z,w)).divNat = z :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (z,w))
  rw [h₁,h₁,← rev_pair]
  refine ⟨?_,hp _⟩
  intro he
  have hv := congrArg Fin.val he
  have hh := B.cells_four
  change 0 = B.cells - (0+1) at hv
  omega

end ToralAbC.Nested.Descent.Dual
