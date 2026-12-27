import R8111Ranks

/-! A stabilized pair of rows, its internal region, and the exact rank graph on all legal histories. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Reachability
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {r : Prop} {B L H R X Y G Q F f g h p s x y z α β : M.obj} {n m k : N M}
open Reach (below succ_mem succ_ord zero_ord ordinalD cmp)


structure Stable (T : Tree M) (H : M.obj) (r : Prop) (B F X G : M.obj) : Prop where
  ordinal : M.Ordinal B
  table : TableAt T H r (M.succ (M.succ B)) F
  recurs : Recurs T H r (M.succ (M.succ B)) F
  sub : M.sub X T.nodes
  graph : Maps M T.nodes B G
  region : ∀ f, M.mem f X ↔ Won T H r f
  cell : ∀ f, Cell M F B f ↔ M.mem f X
  fixed : ∀ f, Cell M F (M.succ B) f ↔ Cell M F B f
  value : ∀ f, M.mem f T.nodes → read M G f = rank T H r f

theorem attractor (T : Tree M) (H : M.obj) (r : Prop) :
    ∃ B F X G, Stable T H r B F X G := by
  obtain ⟨B,o,e⟩ := bound_exists T H r
  obtain ⟨F,t,h⟩ := recursion (succ_ord (succ_ord o)) T H r
  have g := draw_spec T.nodes (rankD T H r (V.root M))
  obtain ⟨X,s⟩ := sep T.nodes (wonD T H r (V.root M))
  have m (x) : M.mem x X ↔ Won T H r x :=
    (s x).trans ⟨And.right,fun a => ⟨a.node,a⟩⟩
  have l : M.mem B (M.succ (M.succ B)) :=
    (succ_mem _ _).mpr (.inr ((succ_mem _ _).mpr (.inl rfl)))
  have k : M.mem (M.succ B) (M.succ (M.succ B)) := (succ_mem _ _).mpr (.inl rfl)
  refine ⟨B,F,X,_,o,t,h,fun _ a => ((s _).mp a).1,g.maps e,m,?_,?_,fun _ a => g.get a⟩
  · intro x
    rw [t.readback,and_iff_right l,reached o e,m]
  intro x
  rw [t.readback,t.readback,and_iff_right k,and_iff_right l,stabilizes o e]

theorem Stable.first (d : Stable T H r B F X G) (v : M.mem f X) :
    Earliest T H r f (read M G f) := by
  rw [d.value _ (d.sub _ v)]
  exact rank_spec ((d.region _).mp v)

theorem Stable.first_cell (d : Stable T H r B F X G) (v : M.mem f X) :
    M.mem (read M G f) B ∧ Cell M F (read M G f) f ∧
      ∀ b, M.mem b (read M G f) → ¬ Cell M F b f := by
  have k := d.graph.2 _ (d.sub _ v)
  have e := d.first v
  refine ⟨k,(d.table.readback _ _).mpr ⟨?_,e.2.1⟩,fun b h u =>
    e.2.2 _ h ((d.table.readback _ _).mp u).2⟩
  exact (succ_mem _ _).mpr (.inr ((succ_mem _ _).mpr (.inr k)))

theorem Stable.hit (d : Stable T H r B F X G) (h : M.sub H T.nodes) : M.sub H X :=
  fun f v => (d.region _).mpr ⟨_,zero_ord M,(zero_stage (T:=T) h r f).mpr v⟩

theorem Stable.closed (d : Stable T H r B F X G) (v : M.mem f T.nodes)
    (t : Force T r (fun g => M.mem g X) f) : M.mem f X := by
  have e : Bounds T H r B := by
    intro g h
    rw [← d.value g h]
    exact d.graph.2 g h
  have w := force_mono (W:=Stage T H r B) (fun g a =>
    (reached d.ordinal e g).mpr ((d.region _).mp a)) t
  exact (d.region _).mpr ⟨_,succ_ord d.ordinal,(successor d.ordinal T H r f).mpr (.inr ⟨v,w⟩)⟩

def Lower (M : Model.{u}) (X G f g : M.obj) :=
  M.mem g X ∧ M.mem (read M G g) (read M G f)

theorem Stable.lower (d : Stable T H r B F X G) (v : M.mem f X) (m : ¬ M.mem f H) :
    Force T r (Lower M X G f) f := by
  have a := d.first v
  obtain ⟨b,e,t⟩ := (unfold_stage a.2.1).2.resolve_left m
  refine force_mono (P:=Stage T H r b) (fun g s => ?_) t
  refine ⟨(d.region _).mpr ⟨_,below a.1 e,s⟩,?_⟩
  rw [d.value _ (unfold_stage s).1]
  exact rank_below a.1 e s

end IU8111DC.TreeGame.Reachability
