import IU882CoinOpen
import IU862NativeClopenCompact
open IU823FO IU16410 IU882 IU821FO Classical
noncomputable section
namespace IU882.Coin
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2200000
set_option maxRecDepth 4200
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M} {r t : Γ → Real M}
variable {P T : Real M → Prop} {B x y z : Real M} {j k m n w : N M}

open IU862.Native.Iteration IU862.Native.Iteration.Raw
def event (P : Real M → Prop) := collect M fun x => M.mem x (C M) ∧ P (view M x)
theorem event_spec (r : Region M P) (x : M.obj) :
    M.mem x (event P) ↔ M.mem x (C M) ∧ P (view M x) := by
  apply collect_spec
  exact sep (C M) (r (RV.view (V.root M)))
theorem event_sub (r : Region M P) : M.sub (event P) (C M) :=
  fun _ h => ((event_spec r _).mp h).1
theorem event_at (r : Region M P) (x : Real M) : M.mem x.v (event P) ↔ P x := by
  rw [event_spec r,view_eq,and_iff_right ((C_spec _).mpr ⟨x,rfl⟩)]
theorem event_local (r : Region M P) (l : IU821FO.Local n P) : TapeLocal M (event P) n := by
  intro x y h; rw [event_at r,event_at r]
  exact ⟨l x y h,l y x (fun i e => (h i e).symm)⟩

variable {F : N M → Real M → Prop}
theorem eventD (d : ChoiceDef M F) (i : Num A a) : V A (fun t => event (F (a t))) := by
  apply V.spec (r:=fun t U => ∀ x, M.mem x U ↔ M.mem x (C M) ∧ F (a t) (view M x))
  · apply D.all
    let x := V.last A.up
    exact (x.mem (V.last A).up).iff
      ((x.mem (V.const _)).and (d i.up.up (RV.view x)))
  · intro t U
    have r : Region M (F (a t)) := fun u => d (Num.const _) u
    exact ⟨fun h => M.ext _ _ fun x => (h x).trans (event_spec r x).symm,
      by rintro rfl; exact event_spec r⟩

def roster (F : N M → Real M → Prop) :=
  InternalGraph M M.omega (fun i => event (F (asN M i)))
theorem roster_graph (d : ChoiceDef M F) :
    GraphOn M M.omega (roster F) (fun i => event (F (asN M i))) :=
  internal_graph_spec (eventD d (Num.norm (V.root M)))
theorem roster_read (d : ChoiceDef M F) (i : N M) :
    read M (roster F) i.v = event (F i) := by
  rw [at_read (roster_graph d) i.ok,asN_v]

theorem stage_def (B : Real M) (j : N M) : ChoiceDef M (stage B j) :=
  fun a b => stageD (RV.const _) (Num.const _) a b

theorem finite_cover (p : Region M P) (o : Overt (fun x => ¬P x))
    (h : ∀ x, P x → OpenAt B j x) : ∃ n, ∀ x, P x → stage B j n x := by
  have r (i : N M) (x : Real M) :
      M.mem x.v (read M (roster (stage B j)) i.v) ↔ stage B j i x := by
    rw [roster_read (stage_def B j),event_at (stageR _ _ _)]
  obtain ⟨k,e⟩ := compact_countable_open_cover (M:=M) (E:=event P) (G:=roster (stage B j))
    (by intro x; simp only [event_at p]; exact o x)
    (by intro i x; simp only [r]; exact (stageL B j i).overt x)
    (by intro x; simp only [r,event_at p]; exact fun a => (covered _ _ _).mp (h x a))
  refine ⟨k,fun x a => ?_⟩
  obtain ⟨i,t,b⟩ := e x ((event_at p x).mpr a)
  exact stage_mono (.inr t) x ((r i x).mp b)

theorem proper (M : Model.{u}) : ¬Null (fun _ : Real M => True) := by
  intro h
  obtain ⟨B,b,e⟩ := h 1
  obtain ⟨n,g⟩ := finite_cover (P:=fun x => x.v = x.v)
    (fun x => x.v.eq x.v) (fun _ a => (a rfl).elim) (fun x _ => e x trivial)
  have r : pow n ≤ charge B 1 n :=
    (level_count n).subset (hit_count B 1 n) (fun _ ⟨x,t⟩ => ⟨x,t,g x rfl⟩)
  have t := ll (stretch_mono 1 r) ((bound_iff _ _).mp b n)
  rw [show (1:N M) = S 0 from rfl,stretch_s,stretch_zero] at t
  have q := strictR (pow n) (pow_pos n)
  rw [p0] at q
  exact nlt t q

theorem meet (a : Conull M P) (b : Null T) : ∃ x, P x ∧ ¬T x := by
  apply byContradiction; intro v
  apply proper M
  exact (((conull _).mp a).either b).sub fun x _ =>
    or_iff_not_imp_left.mpr fun e => byContradiction fun t => v ⟨x,not_not.mp e,t⟩
end IU882.Coin
