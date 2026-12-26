import IU632LiftRelation
import IU823NoI

/-! The game for lifting an internal class-valued map to representatives. -/
namespace InvariantsUniversality.Chapter6.InternalJ
open IU823FO IU823FO.Fusion IU16410
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 600000

def LiftWin (R : M.obj) (s : Fn M) : Prop :=
  Inside s ∧ ∀ p q : Fn M, Inside p → Inside q →
    (∀ n, q n = s (cp (cp n (history p q n)) (p n))) →
    cls (witness q) = read M R (input p q).v

private theorem d_miss {Γ : Type u} {A : Ctx M Γ} {p q : Γ → Fn M} (R : M.obj)
    (hp : FnV A p) (hq : FnV A q) :
    D A (fun a => cls (witness (q a)) ≠ read M R (input (p a) (q a)).v) :=
  ((v_cls hq.response.tape).eq ((V.const R).rd (hp.stream hq).tape.v)).neg

/-- I wins precisely when the response misses the required class. Fusion
fixes the input against a proposed strategy for I while leaving the
response real free, so determinacy supplies a winning strategy for II. -/
theorem lift_game (ad : AD M) {R : M.obj} (h : LiftRelation M R) :
    ∃ s : Fn M, LiftWin R s := by
  let B := M.power (M.power (M.power M.omega))
  let miss := fun z => ∃ f g, z = M.ordered f g ∧ Graph (val M f) f ∧ Graph (val M g) g ∧
    cls (witness (val M g)) ≠ read M R (input (val M f) (val M g)).v
  have dm : D (base M) miss := by
    unfold miss
    repeat' first | with_reducible apply d_miss R | fo3
  obtain ⟨W, hw⟩ := sep (M.power (M.power B)) dm
  have plays (z) (hz : M.mem z W) : ∃ p q, pairPlay (M:=M) p q z := by
    obtain ⟨f, g, e, u, v, _⟩ := ((hw _).mp hz).2
    exact ⟨_, _, f, g, u, v, e⟩
  rcases ad W plays with ⟨s, hs, win⟩ | ⟨s, hs, win⟩
  · obtain ⟨a, ⟨ha, ap⟩, _⟩ := h.1.2 (common s).v ((M.power_spec _ _).mpr (common s).sub)
    obtain ⟨y, rfl⟩ := (mem_quot M a).mp ha
    have hv := bitIn y
    obtain ⟨z, ⟨f, g, hf, hg, rfl⟩, hz⟩ := (win _ _ (first_in hs hv) (second_in hs hv)
      (fun n => by simpa using follows hs hv n)).mpr trivial
    obtain ⟨u, v, e, _, _, bad⟩ := ((hw _).mp hz).2
    obtain ⟨rfl, rfl⟩ := op_inj (M:=M) e
    rw [hf.fun_eq, hg.fun_eq, given hs, fused hs hv, read_spec h.1 ap] at bad
    exact (bad rfl).elim
  · refine ⟨s, hs, ?_⟩
    intro p q hp hq follow
    apply Classical.byContradiction
    intro bad
    apply (win p q hp hq (fun n => by simpa using follow n)).mp
    obtain ⟨f, hf⟩ := hp
    obtain ⟨g, hg⟩ := hq
    refine ⟨_, ⟨_, _, hf, hg, rfl⟩, (hw _).mpr ⟨?_, f, g, rfl,
      by rwa [hf.fun_eq], by rwa [hg.fun_eq], by rwa [hf.fun_eq, hg.fun_eq]⟩⟩
    have fb : M.mem f B := graph_bound hf
    have gb : M.mem g B := graph_bound hg
    apply (M.power_spec _ _).mpr
    intro x hx
    rcases (M.pair_spec _ _ _).mp hx with rfl | rfl <;>
      apply (M.power_spec _ _).mpr <;> intro y hy <;>
      rcases (M.pair_spec _ _ _).mp hy with rfl | rfl <;> assumption

end InvariantsUniversality.Chapter6.InternalJ
