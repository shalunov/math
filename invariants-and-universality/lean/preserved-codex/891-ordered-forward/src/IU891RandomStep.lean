import IU891CategoryStep

/-! A random block may receive rows from several source blocks. At
source cut k we use the assigned rows below k and fill all unresolved
positions with one fresh internal tape. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
open IU881.Freeze
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k l : N M}
variable {p q x y B C E I a b R s t : M.obj} {W T : Word M} {w : Table M}
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

def stageTest (T : Word M) (R E : M.obj) (j : N M) (q : M.obj) (k : N M)
    (p : M.obj) (z : Real M) :=
  Holds T.w T.n E (S j) (snoc j q (stage T R j k p z))

def pending (T : Word M) (R E : M.obj) (j : N M) (q : M.obj) (k : N M) (p : M.obj) :=
  Fair M (stageTest T R E j q k p)

theorem stageTestD (T : Word M) (R E : M.obj) (j : N M) (q : M.obj)
    {k : Γ → N M} {p : Γ → M.obj} {z : Γ → Real M} (d : Num A k) (v : V A p) (h : RV A z) :
    D A (fun x => stageTest T R E j q (k x) (p x) (z x)) :=
  holdsD T.w (Num.const T.n) (V.const E) (Num.const (S j))
    (snocV (Num.const j) (V.const q) (stageV T R j d v h))

theorem pendingD (T : Word M) (R E : M.obj) (j : N M) (q : M.obj)
    {k : Γ → N M} {p : Γ → M.obj} (d : Num A k) (v : V A p) :
    D A (fun x => pending T R E j q (k x) (p x)) := by
  apply fairD
  intro Δ G l z e h
  exact stageTestD T R E j q (show Num G (fun y => k (l y)) from d.v.pull e) (v.pull e) h

theorem fair_constant {P : Prop} : Fair M (fun _ => P) ↔ P :=
  ⟨fun h => Classical.byContradiction fun b => proper M (h.mono (fun _ e => b e)),
    fun h => (fair_true M).mono (fun _ _ => h)⟩

theorem pending_start (h : j < T.n) (tag : M.mem j.v T.tags) (z : Ready T R C j k)
    (hq : At T.w j q) (p E : M.obj) :
    pending T R E j q k p ↔ Holds T.w T.n E j q := by
  rw [step T.w T.valid h hq,coins_event T.valid h (T.random _ h tag)
    (holdsD T.w (Num.const T.n) (V.const E) (Num.const (S j))
      (snocV (Num.const _) (V.const _) (V.root _)))]
  apply fair_congr
  intro x
  unfold stageTest
  rw [stage_initial T R p x ((z h).1 tag)]
  rfl

theorem pending_end (tag : M.mem j.v T.tags) (c : CompleteAt T R C j k) (p E q : M.obj) :
    pending T R E j q k p ↔ Holds T.w T.n E (S j) (snoc j q (newBlock T R C p j)) := by
  apply Iff.trans _ (fair_constant (M:=M))
  apply fair_congr
  intro x
  unfold stageTest
  rw [stage_final T R C p x tag (c.1 tag)]

theorem pending_step (ad : AD M) (m : Matching W T R C) (tag : M.mem j.v T.tags)
    (a : k < W.n) (q p E : M.obj) :
    Big M (law W.w k) (fun x => pending T R E j q (S k) (snoc k p x)) ↔
      pending T R E j q k p := by
  by_cases g : M.mem k.v W.tags
  · rw [coins_event W.valid a (W.random _ a g) (pendingD T R E j q (Num.const (S k))
      (snocV (Num.const _) (V.const _) (V.root _)))]
    have d : OneEvent (stageTest T R E j q k p) := fun v =>
      stageTestD T R E j q (Num.const k) (V.const p) v
    apply Iff.trans _ (fill_fair ad (useD T R j k) (rowSource_in R j) (use_inj m tag k) d)
    apply fair_congr
    intro x
    apply fair_congr
    intro y
    change Holds T.w T.n E (S j) (snoc j q (stage T R j (S k)
      (snoc k p (vector M (W.rows k) (read M W.params k.v) x)) y)) ↔ _
    rw [active_stage m tag k p x y]
    rfl
  · have idle (t) (ht : M.mem t (T.rows j)) : whichBlock R j t ≠ k := by
      have b := (m.random j t ⟨T.tagged _ tag,tag,ht⟩).2.2.1.2.1
      exact fun e => g (e ▸ b)
    apply Iff.trans _ (big_const (W.valid k a).2)
    apply big_congr (W.valid k a).2
    intro x _
    apply fair_congr
    intro z
    unfold stageTest
    rw [idle_stage p x z idle]

theorem random_pass (ad : AD M) (m : Matching W T R C) (h : j < T.n)
    (tag : M.mem j.v T.tags) (ih : Relates W T R C B E (S j))
    (kl : k ≤ l) (ln : l ≤ W.n) (b : Before T R C j k)
    (c : CompleteAt T R C j l) (r : Ready T R C (S j) l)
    (hq : At T.w j q) :
    ∀ p, At W.w k p → AlignedPrefix T R C j p q →
      (Holds W.w W.n B k p ↔ pending T R E j q k p) := by
  suffices u : k ≤ k → ∀ p, At W.w k p → AlignedPrefix T R C j p q →
      (Holds W.w W.n B k p ↔ pending T R E j q k p) from u (refl _)
  apply backwards (r:=fun i => k ≤ i → ∀ p, At W.w i p → AlignedPrefix T R C j p q →
    (Holds W.w W.n B i p ↔ pending T R E j q i p)) _ _ _ kl
  · intro Δ G i d
    apply D.imp ((Num.const _).le d)
    apply D.all
    apply D.imp (atD _ d.up (V.last _))
    apply D.imp (alignedD _ _ _ (Num.const j) (V.last _) (V.const q))
    exact (holdsD _ (Num.const _) (V.const _) d.up (V.last _)).iff
      (pendingD _ _ _ _ _ d.up (V.last _))
  · intro _ x hx e
    rw [pending_end tag c x E q]
    exact ih l ln ((b.later kl).adjoin c) r x hx _
      (extend T.w hq (T.valid _ h).1 (complete_mem m h c ln hx)) (aligned_extend e rfl)
  · intro i il t d x hx e
    have a := tll il ln
    rw [step W.w W.valid a hx,← pending_step ad m tag a q x E]
    apply big_congr (W.valid _ a).2
    intro y hy
    exact t (ll d (le_of_lt (next i))) _ (extend W.w hx (W.valid _ a).1 hy)
      (aligned_more (b.later d) e y)

theorem random_step (ad : AD M) (m : Matching W T R C) (h : j < T.n)
    (tag : M.mem j.v T.tags) (ih : Relates W T R C B E (S j)) : Relates W T R C B E j := by
  intro k _ b z p hp q hq a
  obtain ⟨l,kl,ln,c,r⟩ := random_interval m h tag z
  exact (random_pass ad m h tag ih kl ln b c r hq p hp a).trans (pending_start h tag z hq p E)

end IU891.Ordered
