import IU323Upper
open IU16410 IU823FO Classical
noncomputable section
namespace IU323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : M.obj} {f g : Γ → M.obj}
set_option maxHeartbeats 180000
set_option maxRecDepth 3500
variable {I : Type} [Finite I] {n : Nat}
variable {T : Type} {t : T} {G : CE.System T} {s r : Fin n → M.obj}

def column (M : Model.{u}) (s : Fin n → M.obj) (x : M.obj) : Set (Fin n) :=
  {i | M.mem x (s i)}

theorem support_ne {x : M.obj} : M.mem x (support M s) ↔ column M s x ≠ ∅ := by
  rw [inSupport]
  exact ⟨fun ⟨i,hi⟩ e => (show i ∈ (∅ : Set (Fin n)) from e ▸
    (show i ∈ column M s x from hi)).elim,
    fun h => byContradiction fun k => h (Set.ext fun i =>
      ⟨fun e => (k ⟨i,e⟩).elim,fun e => e.elim⟩)⟩

/-- Closure under finite meets, with the full and empty columns adjoined. -/
abbrev shape (M : Model.{u}) (t : T) (s : Fin n → M.obj) : CE.Shape T where
  tag := t
  arity := n
  cols := {v | ∀ U : Set (Set (Fin n)), ∅ ∈ U → Set.univ ∈ U →
    (∀ a b, a ∈ U → b ∈ U → a ∩ b ∈ U) → (∀ x, column M s x ∈ U) → v ∈ U}
  bot_mem := fun _ h _ _ _ => h
  top_mem := fun _ _ h _ _ => h
  meet_mem := fun ha hb U u v w h => w _ _ (ha U u v w h) (hb U u v w h)

def col (M : Model.{u}) (t : T) (s : Fin n → M.obj) (x : M.obj) : (shape M t s).E :=
  ⟨column M s x,fun _ _ _ _ h => h x⟩

theorem shapeEq (t : T) (h : ∀ x, column M r x ∈ (shape M t s).cols)
    (k : ∀ x, column M s x ∈ (shape M t r).cols) : shape M t s = shape M t r := by
  have sub {s r : Fin n → M.obj} (e : ∀ x, column M r x ∈ (shape M t s).cols) :
      (shape M t r).cols ⊆ (shape M t s).cols :=
    fun _ hv => hv _ (shape M t s).bot_mem (shape M t s).top_mem
      (fun _ _ => (shape M t s).meet_mem) e
  have e : (shape M t s).cols = (shape M t r).cols :=
    Set.Subset.antisymm (sub (s:=r) (r:=s) k) (sub (s:=s) (r:=r) h)
  unfold shape at *
  dsimp at e
  congr 1

def Relation (M : Model.{u}) (G : CE.System T) {m : Nat} (t u : T)
    (s : Fin n → M.obj) (r : Fin m → M.obj) :=
  ∃ σ : (G.M (shape M t s)).Iso (G.M (shape M u r)), G.allow σ ∧
    ∀ x, (G.M _).q (col M u r x) = σ.e ((G.M _).q (col M t s x))

def replaceCol (M : Model.{u}) (s : Fin n → M.obj) (B : Set (Fin n)) (D : M.obj) (i : Fin n) :=
  if i ∈ B then un M (s i) D else cut M (s i) (fun x => ¬ M.mem x D)

theorem vchange (s : Fin n → M.obj) (B : Set (Fin n)) (i : Fin n) (h : V A f) :
    V A (fun x => replaceCol M s B (f x) i) := by
  unfold replaceCol
  by_cases e : i ∈ B
  · simp only [ite_eq_left e]
    exact ((V.const _).pair h).su
  · simp only [ite_eq_right e]
    apply vcut (V.const _)
    fo

theorem column_change (s : Fin n → M.obj) (B : Set (Fin n)) (D x : M.obj) :
    column M (replaceCol M s B D) x = if M.mem x D then B else column M s x := by
  apply Set.ext; intro i
  change M.mem x (replaceCol M s B D i) ↔ _
  unfold replaceCol
  by_cases e : i ∈ B
  · rw [ite_eq_left e,memUn]
    by_cases h : M.mem x D
    · rw [ite_eq_left h]; exact ⟨fun _ => e,fun _ => .inr h⟩
    · rw [ite_eq_right h,or_iff_left h]; rfl
  · rw [ite_eq_right e,cut_spec _ (by fo)]
    by_cases h : M.mem x D
    · rw [ite_eq_left h]; exact ⟨fun k => (k.2 h).elim,fun k => (e k).elim⟩
    · rw [ite_eq_right h,and_iff_left h]; rfl

theorem small_change (hs : ∀ i, Small M (s i)) (B : Set (Fin n)) (h : Small M a) :
    ∀ i, Small M (replaceCol M s B a i) := by
  intro i
  have u := (hs i).un h
  have sub : M.sub (replaceCol M s B a i) (un M (s i) a) := by
    intro x hx
    change i ∈ column M (replaceCol M s B a) x at hx
    rw [column_change] at hx
    split at hx
    next e => exact memUn.mpr (.inr e)
    next => exact memUn.mpr (.inl hx)
  exact ⟨fun _ hx => u.1 _ (sub _ hx),u.2.sub sub⟩

def Reserve (M : Model.{u}) (s : Fin n → M.obj) (D : M.obj) :=
  ∀ x, column M s x ≠ ∅ → ∃ y, ¬ M.mem y D ∧ column M s y = column M s x

theorem cross_rows (B : Set (Fin n)) (h : Reserve M s (un M a b))
    {i j : Fin n} (e : replaceCol M s B a i = replaceCol M s B b j) : s i = s j := by
  apply M.ext; intro x
  change i ∈ column M s x ↔ j ∈ column M s x
  by_cases hx : column M s x = ∅
  · simp [hx]
  obtain ⟨y,hy,k⟩ := h x hx
  have d : column M (replaceCol M s B a) y = column M s x := by
    rw [column_change,ite_eq_right (fun m => hy (memUn.mpr (.inl m))),k]
  have f : column M (replaceCol M s B b) y = column M s x := by
    rw [column_change,ite_eq_right (fun m => hy (memUn.mpr (.inr m))),k]
  have l : i ∈ column M (replaceCol M s B a) y ↔ j ∈ column M (replaceCol M s B b) y := by
    change M.mem y (replaceCol M s B a i) ↔ M.mem y (replaceCol M s B b j)
    rw [e]
  rwa [d,f] at l

theorem recover {o : Bool} {B : Set (Fin n)} (h : Reserve M s (un M a b))
    (u : ∀ x, M.mem x a → column M s x ≠ B)
    (e : pack M o (replaceCol M s B a) = pack M o (replaceCol M s B b)) : M.sub a b := by
  intro x hx
  by_contra hn
  apply u x hx
  apply Set.ext; intro i
  obtain ⟨j,k⟩ := packEq e i
  have q := cross_rows B h k
  have d : column M (replaceCol M s B a) x = B := by rw [column_change,ite_eq_left hx]
  have l : column M (replaceCol M s B b) x = column M s x := by rw [column_change,ite_eq_right hn]
  have f : i ∈ column M (replaceCol M s B a) x ↔ j ∈ column M (replaceCol M s B b) x := by
    change M.mem x (replaceCol M s B a i) ↔ M.mem x (replaceCol M s B b j)
    rw [k]
  rw [d,l] at f
  exact Iff.trans (show M.mem x (s i) ↔ M.mem x (s j) by rw [q]) f.symm

theorem change_shape (B : (shape M t s).E) (h : Reserve M s a) :
    shape M t s = shape M t (replaceCol M s B.val a) := by
  apply shapeEq
  · intro x
    rw [column_change]; split
    · exact B.property
    · exact (col M t s x).property
  · intro x
    by_cases e : column M s x = ∅
    · rw [e]; exact (shape M t _).bot_mem
    obtain ⟨y,hy,k⟩ := h x e
    rw [← k]
    have q := (col M t (replaceCol M s B.val a) y).property
    change column M (replaceCol M s B.val a) y ∈ _ at q
    rwa [column_change,ite_eq_right hy] at q

theorem change_rel {B : (shape M t s).E} (h : Reserve M s a)
    (k : ∀ x, M.mem x a → (G.M _).q (col M t s x) = (G.M _).q B) :
    Relation M G t t s (replaceCol M s B.val a) := by
  let r := replaceCol M s B.val a
  let p : M.obj → (shape M t s).E := fun x => if M.mem x a then B else col M t s x
  have v (x : M.obj) : (G.M _).q (p x) = (G.M _).q (col M t s x) := by
    unfold p; split
    next hx => exact (k x hx).symm
    next => rfl
  have w (x : M.obj) : HEq (p x).val (col M t r x).val := by
    change HEq (p x).val (column M (replaceCol M s B.val a) x)
    rw [column_change]
    unfold p; split <;> rfl
  have aux {A B : CE.Shape T} (e : A = B) (p : M.obj → A.E) (q : M.obj → B.E)
      (w : ∀ x, HEq (p x).val (q x).val) :
      ∃ σ : (G.M A).Iso (G.M B), G.allow σ ∧ ∀ x, (G.M _).q (q x) = σ.e ((G.M _).q (p x)) := by
    subst B
    exact ⟨_,G.id A,fun x => congrArg (G.M A).q (Subtype.ext (eq_of_heq (w x)).symm)⟩
  obtain ⟨σ,u,l⟩ := aux (change_shape B h) p (col M t r) w
  exact ⟨_,u,fun x => (l x).trans (congrArg σ.e (v x))⟩

end IU323
