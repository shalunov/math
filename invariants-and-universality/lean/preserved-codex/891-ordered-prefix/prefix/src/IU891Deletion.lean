import IU891Rows

/-! Arbitrary internally finite order-preserving deletion with a graph
at every retained factor. No commutation is used in this theorem. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k : N M}
variable {p x y B C E : M.obj}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000


variable {w u : Table M} {m : N M} {r f : M.obj}

def selectIndex (r : M.obj) (j : N M) := asN M (read M r j.v)
def output (r f p : M.obj) (j : N M) :=
  read M (read M f j.v) (read M p (selectIndex r j).v)

def CutAt (r : M.obj) (m k t : N M) :=
  (∀ j, j < t → selectIndex r j < k) ∧ (t < m → k ≤ selectIndex r t)

def MatchAt (r f : M.obj) (t : N M) (p q : M.obj) :=
  ∀ j, j < t → read M q j.v = output r f p j

theorem cutD (r : M.obj) (m : N M) {a b : Γ → N M} (e : Num A a) (g : Num A b) :
    D A (fun x => CutAt r m (a x) (b x)) := by
  unfold CutAt selectIndex
  fo

theorem matchD (r f : M.obj) {a : Γ → N M} {b c : Γ → M.obj}
    (d : Num A a) (e : V A b) (g : V A c) :
    D A (fun x => MatchAt r f (a x) (b x) (c x)) := by
  unfold MatchAt output selectIndex
  fo

structure Aligned (w : Table M) (n : N M) (u : Table M) (m : N M) (r f : M.obj) : Prop where
  inside : ∀ j, j < m → selectIndex r j < n
  strict : ∀ i j, i < j → j < m → selectIndex r i < selectIndex r j
  graph : ∀ j, j < m → Maps M (space w (selectIndex r j)) (space u j) (read M f j.v)
  push : ∀ j, j < m → ∀ B, M.sub B (space u j) →
    (M.mem B (law u j) ↔ M.mem (IU882.inv M (space w (selectIndex r j)) (read M f j.v) B)
      (law w (selectIndex r j)))

def gather (r f : M.obj) (m : N M) (p : M.obj) :=
  graphOn M m.v (fun x => output r f p (asN M x))

theorem gatherV (r f : M.obj) (m : N M) {a : Γ → M.obj} (d : V A a) :
    V A (fun x => gather r f m (a x)) := by
  apply vgraph (V.const _)
  unfold output selectIndex
  fo

theorem gather_read (r f : M.obj) (m : N M) (p : M.obj) :
    MatchAt r f m p (gather r f m p) := by
  intro j hj
  have d : V (base M) (fun x => output r f p (asN M x)) := by unfold output selectIndex; fo
  rw [gather,rd_graph d hj,asN_v]

theorem gather_at (z : Valid u m) (a : Aligned w n u m r f) (hp : At w n p) :
    At u m (gather r f m p) := by
  have d : V (base M) (fun x => output r f p (asN M x)) := by unfold output selectIndex; fo
  have h (j) (hj : j < m) : M.mem (output r f p j) (space u j) :=
    (a.graph j hj).2 _ (hp.2 _ (a.inside _ hj))
  refine ⟨maps_graph d ?_,fun j hj => ?_⟩
  · intro x hx
    let j : N M := ⟨x,Slots.nat_sub m _ hx⟩
    change M.mem (output r f p (asN M j.v)) u.cap
    rw [asN_v]
    exact (z j hx).1 _ (h j hx)
  · rw [gather_read r f m p j hj]
    exact h j hj

theorem match_more {q : M.obj} (c : CutAt r m k i) (e : MatchAt r f i p q) (x : M.obj) :
    MatchAt r f i (snoc k p x) q := by
  intro j hj
  unfold output
  rw [snoc_read _ _ (c.1 _ hj)]
  exact e j hj

theorem deletion_read (v : Valid w n) (z : Valid u m) (a : Aligned w n u m r f)
    (e : ∀ p, At w n p → (M.mem p B ↔ M.mem (gather r f m p) C)) (h : k ≤ n) :
    ∀ i, i ≤ m → CutAt r m k i → ∀ p, At w k p → ∀ q, At u i q → MatchAt r f i p q →
      (Holds w n B k p ↔ Holds u m C i q) := by
  apply backwards (r:=fun k => ∀ i, i ≤ m → CutAt r m k i → ∀ p, At w k p →
    ∀ q, At u i q → MatchAt r f i p q → (Holds w n B k p ↔ Holds u m C i q)) _ _ _ h
  · intro Γ A k d
    apply D.allN
    have t := Num.norm (V.last A)
    apply D.imp (t.le (Num.const _))
    apply D.imp (cutD r m d.up t)
    apply D.all
    apply D.imp (atD w d.up.up (V.last _))
    apply D.all
    apply D.imp (atD u t.up.up (V.last _))
    apply D.imp (matchD r f t.up.up (V.last A.up).up (V.last _))
    exact (holdsD w (Num.const _) (V.const _) d.up.up.up (V.last A.up).up).iff
      (holdsD u (Num.const _) (V.const _) t.up.up (V.last _))
  · intro i l c p hp q hq g
    have eq := l.elim id (fun t => (nlt (c.2 t) (a.inside _ t)).elim)
    subst i
    have b := tup_ext u hq (gather_at z a hp) fun j hj =>
      (g _ hj).trans (gather_read _ _ _ _ _ hj).symm
    rw [finish,finish,e p hp,b]
  intro k hk ih i l c p hp q hq g
  rw [step w v hk hp]
  have more (x) (hx : M.mem x (space w k)) := extend w hp (v k hk).1 hx
  have ignore (later : i < m → k < selectIndex r i) :
      Big M (law w k) (fun x => Holds w n B (S k) (snoc k p x)) ↔ Holds u m C i q := by
    have c' : CutAt r m (S k) i :=
      ⟨fun _ hj => trans (c.1 _ hj) (next _),fun t => Sle.mpr (later t)⟩
    exact (big_congr (q:=fun _ => Holds u m C i q) (v k hk).2 (fun x hx =>
      ih i l c' _ (more x hx) q hq (match_more c g x))).trans (big_const (v k hk).2)
  rcases l with eq|hi
  · exact ignore (fun t => (ne_of_lt t eq).elim)
  rcases c.2 hi with eq|later
  · subst k
    have c' : CutAt r m (S (selectIndex r i)) (S i) := by
      refine ⟨fun j hj => ltS.mpr ?_,fun t => Sle.mpr (a.strict _ _ (next _) t)⟩
      rcases ltS.mp hj with rfl|t
      · exact refl _
      · exact le_of_lt (c.1 j t)
    rw [step u z hi hq]
    have d := holdsD u (Num.const m) (V.const C) (Num.const (S i))
      (snocV (Num.const i) (V.const q) (V.root M))
    rw [IU882.big_pull (v _ hk).2 (z i hi).2 (a.graph i hi) (a.push i hi) d]
    apply big_congr (v _ hk).2
    intro x hx
    apply ih _ (Sle.mpr hi) c' _ (more x hx) _ (extend u hq (z i hi).1 ((a.graph i hi).2 x hx))
    intro j hj
    rcases ltS.mp hj with eq|hj'
    · subst j
      unfold output
      rw [snoc_last,snoc_last]
    · rw [snoc_read _ _ hj']
      exact match_more c g x j hj'
  · exact ignore (fun _ => later)

def deletion (w : Table M) (n m : N M) (r f : M.obj) :=
  graphOn M (tuples w n) (gather r f m)

theorem deletion_map (v : Valid w n) (z : Valid u m) (a : Aligned w n u m r f) :
    Realizes M (tuples w n) (wordLaw w n) (tuples u m) (wordLaw u m) (deletion w n m r f) := by
  have d := gatherV r f m (V.root M)
  refine ⟨oldUltra (wordUltra v),oldUltra (wordUltra z),maps_graph d (fun _ h =>
    (mem_tuples u _ _).mpr (gather_at z a ((mem_tuples w _ _).mp h))),fun C s => ?_⟩
  rw [wordLaw,wordLaw,mem_suffix,mem_suffix,and_iff_right s,and_iff_right (pull_sub _ _ _)]
  symm
  apply deletion_read v z a _ (zle n) 0 (zle m)
    ⟨fun j hj => (lt0 j hj).elim,fun _ => zle _⟩ _ (empty_at w) _ (empty_at u)
    (fun j hj => (lt0 j hj).elim)
  intro p hp
  have h := (mem_tuples w _ _).mpr hp
  rw [mem_pull,and_iff_right h,deletion,rd_graph d h]

end IU891.Ordered
