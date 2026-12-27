import R8111Support

/-! Recursion and uniqueness on internal ordinals. Entry at zero, a successor, or a limit. -/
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


theorem stage_mono (o : M.Ordinal α) (e : M.mem β α) (h : Stage T H r β f) :
    Stage T H r α f := by
  obtain ⟨v,l|⟨b,g,t⟩⟩ := unfold_stage h
  · exact (stage_eq o _ _ _ _).mpr ⟨v,.inl l⟩
  exact (stage_eq o _ _ _ _).mpr ⟨v,.inr ⟨b,o.1 _ e _ g,t⟩⟩

theorem zero_stage (u : M.sub H T.nodes) (r : Prop) (x : M.obj) :
    Stage T H r M.empty x ↔ M.mem x H := by
  rw [stage_eq (zero_ord M)]
  exact ⟨fun h => h.2.elim id (fun ⟨b,l,_⟩ => (M.empty_spec b l).elim),
    fun h => ⟨u _ h,.inl h⟩⟩

theorem successor (o : M.Ordinal α) (T : Tree M) (H : M.obj) (r : Prop) (x : M.obj) :
    Stage T H r (M.succ α) x ↔ Stage T H r α x ∨
      (M.mem x T.nodes ∧ Force T r (Stage T H r α) x) := by
  constructor
  · intro h
    obtain ⟨v,l|⟨b,g,t⟩⟩ := unfold_stage h
    · exact .inl ((stage_eq o _ _ _ _).mpr ⟨v,.inl l⟩)
    rcases (succ_mem α b).mp g with rfl|d
    · exact .inr ⟨v,t⟩
    exact .inl ((stage_eq o _ _ _ _).mpr ⟨v,.inr ⟨b,d,t⟩⟩)
  rintro (h|⟨v,t⟩)
  · exact stage_mono (succ_ord o) ((succ_mem _ _).mpr (.inl rfl)) h
  exact (stage_eq (succ_ord o) _ _ _ _).mpr ⟨v,.inr ⟨α,(succ_mem _ _).mpr (.inl rfl),t⟩⟩

theorem limit_stage (o : M.Ordinal α) (z : M.mem M.empty α)
    (s : ∀ b, M.mem b α → M.mem (M.succ b) α) (T : Tree M) (H : M.obj) (r : Prop) (x : M.obj) :
    Stage T H r α x ↔ ∃ b, M.mem b α ∧ Stage T H r b x := by
  constructor
  · intro h
    obtain ⟨v,l|⟨b,g,t⟩⟩ := unfold_stage h
    · exact ⟨_,z,(stage_eq (zero_ord M) _ _ _ _).mpr ⟨v,.inl l⟩⟩
    exact ⟨_,s _ g,(successor (below o g) _ _ _ _).mpr (.inr ⟨v,t⟩)⟩
  exact fun ⟨_,g,t⟩ => stage_mono o g t

def Recurs (T : Tree M) (H : M.obj) (r : Prop) (α G : M.obj) :=
  ∀ a, M.mem a α → ∀ x, Cell M G a x ↔ M.mem x T.nodes ∧
    (M.mem x H ∨ ∃ b, M.mem b a ∧ Force T r (Cell M G b) x)

theorem recursion (o : M.Ordinal α) (T : Tree M) (H : M.obj) (r : Prop) :
    ∃ G, TableAt T H r α G ∧ Recurs T H r α G := by
  obtain ⟨G,t⟩ := table_exists T H r α
  refine ⟨G,t,fun a h x => ?_⟩
  rw [t.readback,and_iff_right h,stage_eq (below o h)]
  apply and_congr Iff.rfl
  apply or_congr Iff.rfl
  apply exists_congr
  intro b
  apply and_congr_right
  intro l
  have e : Cell M G b = Stage T H r b :=
    funext fun i => propext ((t.readback b i).trans (and_iff_right (o.1 a h b l)))
  rw [e]

theorem recurs_unique (o : M.Ordinal α) (g : Recurs T H r α G) (h : Recurs T H r α F)
    (e : M.mem β α) (x : M.obj) : Cell M G β x ↔ Cell M F β x := by
  let B := fun a => ∃ i, ¬(Cell M G a i ↔ Cell M F a i)
  have d : D (base M) B := by
    apply D.ex
    let n := V.last (base M)
    let a := (V.root M).up
    exact ((cellD (V.const G) a n).iff (cellD (V.const F) a n)).neg
  obtain ⟨S,s⟩ := sep α d
  apply not_not.mp
  intro bad
  have m := (s β).mpr ⟨e,x,bad⟩
  obtain ⟨a,t,k⟩ := M.foundation S (fun v => M.empty_spec β (v ▸ m))
  obtain ⟨l,i,u⟩ := (s a).mp t
  apply u
  rw [g a l,h a l]
  apply and_congr Iff.rfl
  apply or_congr Iff.rfl
  apply exists_congr
  intro b
  apply and_congr_right
  intro y
  have eq : Cell M G b = Cell M F b :=
    funext fun j => propext (not_not.mp fun v =>
      k _ y ((s b).mpr ⟨o.1 a l b y,j,v⟩))
  rw [eq]

end IU8111DC.TreeGame.Reachability
