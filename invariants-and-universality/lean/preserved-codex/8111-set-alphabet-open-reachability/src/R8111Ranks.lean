import R8111Stages

/-! Model ordinal ranks by Foundation. Replacement on the entire set of nodes supplies a common bound. -/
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
variable {T : Tree M} {r : Prop} {H R X Y G Q F f g h p s x y z α β : M.obj} {n m k : N M}
open Reach (below succ_mem succ_ord zero_ord ordinalD cmp)


def Won (T : Tree M) (H : M.obj) (r : Prop) (f : M.obj) :=
  ∃ a, M.Ordinal a ∧ Stage T H r a f

def Earliest (T : Tree M) (H : M.obj) (r : Prop) (f a : M.obj) :=
  M.Ordinal a ∧ Stage T H r a f ∧ ∀ b, M.mem b a → ¬ Stage T H r b f

def rank (T : Tree M) (H : M.obj) (r : Prop) (f : M.obj) := pick M.empty (Earliest T H r f)

theorem wonD (T : Tree M) (H : M.obj) (r : Prop) (v : V C a) :
    D C (fun t => Won T H r (a t)) := by
  apply D.ex
  exact (ordinalD (V.last C)).and (stageD T H r (V.last C) v.up)

theorem earliestD (T : Tree M) (H : M.obj) (r : Prop) (w : V C b) (v : V C a) :
    D C (fun t => Earliest T H r (b t) (a t)) := by
  apply D.and (ordinalD v)
  apply D.and (stageD T H r v w)
  apply D.all
  exact ((V.last C).mem v.up).imp (stageD T H r (V.last C) w.up).neg

theorem rankD (T : Tree M) (H : M.obj) (r : Prop) (v : V C a) :
    V C (fun t => rank T H r (a t)) :=
  V.pick (r:=fun t => Earliest T H r (a t)) (V.const _) (earliestD T H r v.up (V.last C))

theorem Won.node (w : Won T H r f) : M.mem f T.nodes := by
  obtain ⟨_,_,t⟩ := w
  exact (unfold_stage t).1

theorem rank_spec (h : Won T H r x) : Earliest T H r x (rank T H r x) := by
  obtain ⟨a,o,t⟩ := h
  obtain ⟨S,s⟩ := sep (M.succ a) (stageD T H r (V.root M) (V.const x))
  have l := (s a).mpr ⟨(succ_mem a a).mpr (.inl rfl),t⟩
  obtain ⟨b,u,k⟩ := M.foundation S (fun e => M.empty_spec a (e ▸ l))
  obtain ⟨j,d⟩ := (s b).mp u
  have ord := succ_ord o
  have f : Earliest T H r x b :=
    ⟨below ord j,d,fun c m v => k _ m ((s c).mpr ⟨ord.1 _ j _ m,v⟩)⟩
  have unique (c) (g : Earliest T H r x c) : c = b := by
    rcases cmp g.1 f.1 with e|e|e
    · exact e
    · exact (f.2.2 _ e g.2.1).elim
    exact (g.2.2 _ e d).elim
  rw [rank,pick_spec f unique]
  exact f

theorem outside_rank (h : ¬ Won T H r x) : rank T H r x = M.empty :=
  (pick_iff M.empty (Earliest T H r x) M.empty).mpr
    (.inr ⟨rfl,fun ⟨a,k,_⟩ => h ⟨a,k.1,k.2.1⟩⟩) |>.symm

theorem rank_ordinal (T : Tree M) (H : M.obj) (r : Prop) (x : M.obj) :
    M.Ordinal (rank T H r x) := by
  by_cases h : Won T H r x
  · exact (rank_spec h).1
  rw [outside_rank h]
  exact zero_ord _

theorem rank_below (o : M.Ordinal α) (l : M.mem β α) (t : Stage T H r β x) :
    M.mem (rank T H r x) α := by
  have u := below o l
  have k := rank_spec (T:=T) (H:=H) (r:=r) (x:=x) ⟨β,u,t⟩
  rcases cmp k.1 u with e|e|e
  · rwa [e]
  · exact o.1 _ l _ e
  exact (k.2.2 β e t).elim

def Bounds (T : Tree M) (H : M.obj) (r : Prop) (α : M.obj) :=
  ∀ f, M.mem f T.nodes → M.mem (rank T H r f) α

theorem bound_exists (T : Tree M) (H : M.obj) (r : Prop) :
    ∃ B, M.Ordinal B ∧ Bounds T H r B := by
  let v := rankD T H r (V.root M)
  obtain ⟨S,s⟩ := replace T.nodes (f:=fun f => M.succ (rank T H r f))
    (v.pair (v.pair v)).su
  have each (b) (h : M.mem b S) : M.Ordinal b := by
    obtain ⟨z,_,rfl⟩ := (s b).mp h
    exact succ_ord (rank_ordinal _ _ _ _)
  have o : M.Ordinal (M.sUnion S) :=
    Brief824.Relative.sup_ord (Packed.ambient_zf M) (S:=S) each
  refine ⟨_,o,fun x a => (M.union_spec _ _).mpr ⟨M.succ (rank T H r x),?_,?_⟩⟩
  · exact (s _).mpr ⟨_,a,rfl⟩
  exact (succ_mem _ _).mpr (.inl rfl)

theorem reached (o : M.Ordinal α) (e : Bounds T H r α) (x : M.obj) :
    Stage T H r α x ↔ Won T H r x :=
  ⟨fun h => ⟨_,o,h⟩,fun h => stage_mono o (e x h.node) (rank_spec h).2.1⟩

theorem stabilizes (o : M.Ordinal α) (e : Bounds T H r α) (x : M.obj) :
    Stage T H r (M.succ α) x ↔ Stage T H r α x := by
  rw [reached o e]
  exact ⟨fun h => ⟨_,succ_ord o,h⟩,
    fun h => stage_mono (succ_ord o) ((succ_mem _ _).mpr (.inl rfl)) ((reached o e x).mpr h)⟩

end IU8111DC.TreeGame.Reachability
