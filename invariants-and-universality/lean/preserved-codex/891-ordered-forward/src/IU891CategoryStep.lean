import IU891Frontier

/-! Skip inactive source intervals and transfer each retained category
quantifier exactly once, at its assigned location. -/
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

theorem ignore_interval (W : Word M) (k_le : k ≤ l) (l_le : l ≤ W.n)
    (b : Before T R C j k) (q : M.obj) {P : Prop}
    (h : ∀ p, At W.w l p → AlignedPrefix T R C j p q → (Holds W.w W.n B l p ↔ P))
    (hp : At W.w k p) (a : AlignedPrefix T R C j p q) :
    Holds W.w W.n B k p ↔ P := by
  have d {Δ : Type u} {G : Ctx M Δ} : D G (fun _ => P) := by
    by_cases g : P
    · exact ((V.const M.empty).eq (V.const M.empty)).congr (fun _ => iff_of_true rfl g)
    · exact ((V.const M.empty).eq (V.const M.empty)).neg.congr
        (fun _ => iff_of_false (fun z => z rfl) g)
  suffices t : k ≤ k → ∀ p, At W.w k p → AlignedPrefix T R C j p q →
      (Holds W.w W.n B k p ↔ P) from t (refl _) _ hp a
  apply backwards (r:=fun i => k ≤ i → ∀ p, At W.w i p → AlignedPrefix T R C j p q →
    (Holds W.w W.n B i p ↔ P)) _ _ _ k_le
  · intro Δ G i e
    apply D.imp ((Num.const k).le e)
    apply D.all
    apply D.imp (atD _ e.up (V.last _))
    apply D.imp (alignedD _ _ _ (Num.const j) (V.last _) (V.const q))
    exact (holdsD _ (Num.const _) (V.const _) e.up (V.last _)).iff d
  · exact fun _ => h
  intro i hi ih l' r hr g
  have y := tll hi l_le
  rw [step W.w W.valid y hr]
  exact (big_congr (q:=fun _ => P) (W.valid i y).2 fun x hx =>
    ih (ll l' (le_of_lt (next _))) _ (extend W.w hr (W.valid i y).1 hx)
      (aligned_more (b.later l') g x)).trans (big_const (W.valid _ y).2)

theorem terminal_relation (m : Matching W T R C)
    (e : ∀ p, At W.w W.n p → (M.mem p B ↔ M.mem (assemble T R C p) E)) :
    Relates W T R C B E T.n := by
  intro k l b _ p hp q hq a
  rw [finish]
  apply ignore_interval W l (refl _) b q _ hp a
  intro z hz g
  have eq := tup_ext T.w hq (assemble_at m hz)
    (fun _ u => (g _ u).trans (assemble_read _ _ _ _ u).symm)
  rw [finish,e z hz,eq]

theorem category_ready (m : Matching W T R C) (h : T.cat j) :
    Ready T R C (S j) (S (whichCat C j)) := by
  intro l
  exact ⟨fun g _ e => Sle.mpr ((m.order _ _ _ ⟨l,g,e⟩ h).2 (next j)),
    fun g => Sle.mpr (category_strict m h ⟨l,g⟩ (next _))⟩

theorem category_step (m : Matching W T R C) (h : T.cat j)
    (ih : Relates W T R C B E (S j)) : Relates W T R C B E j := by
  intro k _ b z p hp q hq a
  have l := (z h.1).2 h.2
  have g := (m.category j h).2.2
  have c := W.category _ g.1 g.2
  have u := T.category j h.1 h.2
  apply ignore_interval W l (le_of_lt g.1) b q _ hp a
  intro w hw aw
  rw [step W.w W.valid g.1 hw,step T.w T.valid h.1 hq]
  have d := holdsD T.w (Num.const T.n) (V.const E) (Num.const (S j))
    (snocV (Num.const j) (V.const q) (V.root M))
  apply Iff.trans _ ((cat_event c d).trans (cat_event u d).symm)
  apply big_congr (W.valid _ g.1).2
  intro x hx
  have t : M.mem x (space T.w j) := by rwa [u.domain,← c.domain]
  have w' := extend W.w hw (W.valid _ g.1).1 hx
  have q' := extend T.w hq (T.valid j h.1).1 t
  have prev := b.later l
  have prev' := prev.later (le_of_lt (next (whichCat C j)))
  apply ih _ (Sle.mpr g.1) (prev'.adjoin
    ⟨fun ht => (h.2 ht).elim,fun _ => next _⟩) (category_ready m h) _ w' _ q'
  apply aligned_extend (aligned_more prev aw x)
  rw [newBlock,ite_eq_right h.2,snoc_last]

/-- The next retained category is the right endpoint of the source
interval for this target block. The last interval can end at W.n. -/
theorem random_interval (m : Matching W T R C) (h : j < T.n) (tag : M.mem j.v T.tags)
    (z : Ready T R C j k) :
    ∃ l, k ≤ l ∧ l ≤ W.n ∧ CompleteAt T R C j l ∧ Ready T R C (S j) l := by
  obtain ⟨t,ht⟩ := (T.random j h tag).nonempty
  have ht' : T.site j t := ⟨h,tag,ht⟩
  have e := (z h).1 tag t ht
  rcases Sle.mpr h with eq|l
  · exact ⟨W.n,ll e (le_of_lt (m.random _ _ ht').2.2.1.1),refl _,
      ⟨fun _ _ u => (m.random _ _ ⟨h,tag,u⟩).2.2.1.1,fun b => (b tag).elim⟩,
      fun f => (ne_of_lt f eq).elim⟩
  · have g : T.cat (S j) := ⟨l,fun w => (T.alternating j l).mp w tag⟩
    have f (s) (u : M.mem s (T.rows j)) :=
      (m.order _ _ _ (show T.site j s from ⟨h,tag,u⟩) g).1 (next _)
    exact ⟨whichCat C (S j),ll e (le_of_lt (f _ ht)),le_of_lt (m.category _ g).2.2.1,
      ⟨fun _ => f,fun b => (b tag).elim⟩,fun _ => ⟨fun b => (g.2 b).elim,fun _ => refl _⟩⟩

end IU891.Ordered
