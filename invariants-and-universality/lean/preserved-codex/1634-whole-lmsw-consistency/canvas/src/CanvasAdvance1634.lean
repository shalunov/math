import CanvasVotes1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Canvas
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
namespace Target
open IU1634.Native.Canvas.System
variable {a : Target V} {g : System V} {M : V.obj}

theorem advance (s : a.Ready g) (hp : (g.cut r).valid p) (c : a.correct p) (h : a.through p r)
    (d : V.mem r a.D) (dom : ∀ x y, V.atPair a.F x y → V.mem x a.D ∧ V.mem y a.D) :
    ∃ q, (g.cut (V.succ r)).valid q ∧ Strong V q p ∧ a.correct q ∧ a.through q (V.succ r) := by
  obtain ⟨M,w⟩ := V.defineSet a.S (fun i => V.atPair a.P i r) (by slots1634)
  have b : V.sub M (stages V p) := fun _ m => c.1 _ ((w _).mp m).1
  obtain ⟨t,q,l,u,v⟩ := install (s.vertices.1 _ d) hp b
    (fun _ m => s.marks _ _ ((w _).mp m).1 d ((w _).mp m).2) (F:=a.F) (H:=a.E) (by
      intro t j
      obtain ⟨e,f⟩ := prior_correct c h j.2.2 j.1.2.1
      exact good s w j.1 e f d dom)
  obtain ⟨m,n⟩ := prior_correct c h l.2.2 l.1.2.1
  refine ⟨q,v,u.down.trans l.2.2,⟨fun _ e => u.down.1 _ (m.1 _ e),?_,?_⟩,?_⟩
  · intro i x hi j
    rcases (u.dom _).mp j.2 with old|rfl
    · exact (u.down.2.2.1 _ _ (m.1 _ hi) old).trans (m.2.1 _ _ hi ⟨j.1,old⟩)
    rw [u.ink_eq]
    refine ⟨fun x => x.elim ?_ (fun y => ((w _).mp y.2).2),
      fun x => .inr ⟨rfl,(w _).mpr ⟨hi,x⟩⟩⟩
    exact fun j => (never (l.1.2.1 _ (l.1.1.pt j).2)).elim
  · intro x y hx hy f
    by_cases pair : x = r ∨ y = r
    · rw [u.edge _ _ ⟨(u.dom _).mp hx.2,(u.dom _).mp hy.2,pair⟩]
      simp only [tint,f,true_and,not_true_eq_false,false_and,or_false]
    have x' := ((u.dom _).mp hx.2).resolve_right fun eq => pair (.inl eq)
    have y' := ((u.dom _).mp hy.2).resolve_right fun eq => pair (.inr eq)
    exact (u.down.2.2.2 _ _ x' y').trans (m.2.2 _ _ ⟨hx.1,x'⟩ ⟨hy.1,y'⟩ f)
  intro x hx j
  exact (u.dom _).mpr (((V.mem_succ _ _).mp j).imp_left (n _ hx))

def step (a : Target V) (g : System V) (x t : V.obj) :=
  V.mem x a.D ∧ g.full.valid t ∧ V.sub (vertices V t) (V.succ x) ∧
    a.correct t ∧ a.through t (V.succ x)

theorem stepDP (a : Target V) (g : System V) : Internal2 V (a.step g) := by
  intro X C x t u v
  exact (DP.mem u (DF.const _ a.D)).both ((validDP (g.coded _) v).both
    ((DP.sub (vtDF V v) u.succ).both ((a.correctDP v v).both (a.throughDP v u.succ))))

theorem start (s : a.Ready g) (r : V.obj) : ∃ p, (g.cut r).valid p ∧ a.correct p := by
  refine ⟨_,g.top r s.stages,?_⟩
  simp only [correct,present,stages,vertices,tile,π₀_pair,π₁_pair]
  exact ⟨fun _ i => i,fun _ _ _ h => (V.laws.empty_spec _ h.2).elim,
    fun _ _ h => (V.laws.empty_spec _ h.2).elim⟩
end Target
end Canvas
end
end IU1634.Native
