import IU8101Fresh

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace Category
variable {X Dm C R E W O U L x y z t : M.obj} {h n m : N M}
open ProductSpace

variable {G : M.obj}

def OpenRows (M : Model.{u}) (X Dm U : M.obj) := On M M.omega U ∧ ∀ i : N M,
  M.sub (read M U i.v) (read M X i.v) ∧
  OpenIn M (read M X i.v) (read M Dm i.v) (read M U i.v) ∧
  ∃ x, M.mem x (read M U i.v)

def Permitted (M : Model.{u}) (X Dm C E G : M.obj) (i : N M) (x : M.obj) :=
  Selected M X Dm C E G i →
  (unitSpace X Dm C i).Ball (side X Dm C G i) ((unitSpace X Dm C i).single x)

theorem permittedD (X Dm C E G : M.obj) {i : Γ → N M} {x : Γ → M.obj}
    (j : Num A i) (v : V A x) : D A (fun t => Permitted M X Dm C E G (i t) (x t)) := by
  apply D.imp (selectedD _ _ _ _ _ j)
  apply (full M X Dm C).ballBlockD (oneV j) (sideN _ _ _ _ j)
  unfold single tab
  apply V.pick (V.const _)
  change D A.up (fun a => ∀ z, M.mem z a.2 ↔
    ∃ y, M.mem y (one (i a.1)) ∧ z = M.ordered y (x a.1))
  repeat' first | with_reducible apply oneV | fo2

theorem regions (p : Codes M X Dm C R) (E G : M.obj) :
    ∃ U, OpenRows M X Dm U ∧ ∀ i : N M, ∀ z, M.mem z (Part M X (one i)) →
      (M.mem (read M z i.v) (read M U i.v) ↔
        (Selected M X Dm C E G i → (unitSpace X Dm C i).Ball (side X Dm C G i) z)) := by
  let F := fun j => Chart.part M (read M X j) (Permitted M X Dm C E G (asN M j))
  have d : V (base M) F := by
    unfold F Chart.part
    apply V.pick (V.const _)
    repeat' first | with_reducible apply permittedD | fo2
  obtain ⟨k,w⟩ := tab_spec M.omega d
  let U := tab M M.omega F
  have a (i : N M) (x) : M.mem x (read M U i.v) ↔
      M.mem x (read M X i.v) ∧ Permitted M X Dm C E G i x := by
    unfold U
    rw [w _ i.ok]
    unfold F
    rw [asN_v]
    exact Chart.part_spec (permittedD _ _ _ _ _ (Num.const _) (V.root M)) x
  have b (i : N M) (z) (hz : M.mem z (Part M X (one i))) :
      M.mem (read M z i.v) (read M U i.v) ↔
        (Selected M X Dm C E G i → (unitSpace X Dm C i).Ball (side X Dm C G i) z) := by
    have t := only_at X Dm C i
    rw [a,and_iff_right (coord (B:=unitSpace X Dm C i) hz t.at_index),Permitted,t.inverse hz]
  refine ⟨U,⟨k,fun i => ⟨fun _ h => ((a i _).mp h).1,?_,?_⟩⟩,b⟩
  · intro x hx r
    have t := only_at X Dm C i
    by_cases l : Selected M X Dm C E G i
    · obtain ⟨n,g⟩ := (unit_valid p i).ball_open _ _ (t.make hx) (((a i x).mp r).2 l)
      refine ⟨n,fun y hy u => (a i y).mpr ⟨hy,fun _ => g _ (t.make hy) (t.near ?_)⟩⟩
      rw [single_read _ _ _ t.at_index,single_read _ _ _ t.at_index]
      exact u
    exact ⟨0,fun y hy _ => (a i y).mpr ⟨hy,fun h => (l h).elim⟩⟩
  exact ⟨_,(b i _ ((unit_valid p i).point (side X Dm C G i))).mpr
    (fun _ => (unit_valid p i).basic _)⟩
end Category
end IU8101.FO
