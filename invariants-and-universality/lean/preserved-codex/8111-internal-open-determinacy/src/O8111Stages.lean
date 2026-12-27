import O8111Recursion

/-! The recursion is unique on each internal ordinal. Its slices have the initial, successor, and limit laws of the monotone attractor. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {a b c : Γ → M.obj}
variable {O U G X α β : M.obj} {x y n d : N M} {p q : Plays M}

namespace Reach

theorem below (o : M.Ordinal α) (e : M.mem β α) : M.Ordinal β :=
  Brief824.ZF.downward (M:=M.toSets) o e

theorem succ_mem (α β : M.obj) : M.mem β (M.succ α) ↔ β = α ∨ M.mem β α :=
  (Packed.ambient_zf M).succ_iff α β

theorem succ_ord (o : M.Ordinal α) : M.Ordinal (M.succ α) :=
  (Packed.ambient_zf M).succ_ord (x:=α) o

theorem zero_ord (M : Model.{u}) : M.Ordinal M.empty :=
  below (M:=M) (Packed.ambient_zf M).omega_ord M.infinity.1.1

theorem stage_mono (o : M.Ordinal α) (e : M.mem β α) (h : Stage O β x) : Stage O α x := by
  obtain ⟨v,l|⟨b,g,t⟩⟩ := unfold_stage h
  · exact (stage_eq o _ _).mpr ⟨v,.inl l⟩
  exact (stage_eq o _ _).mpr ⟨v,.inr ⟨b,o.1 _ e _ g,t⟩⟩

theorem zero_stage (O : M.obj) (x : N M) : Stage O M.empty x ↔ Hit O x := by
  rw [stage_eq (zero_ord M)]
  exact ⟨fun h => h.2.elim id (fun ⟨b,l,_⟩ => (M.empty_spec b l).elim),
    fun h => ⟨hit_valid h,.inl h⟩⟩

theorem successor (o : M.Ordinal α) (O : M.obj) (x : N M) :
    Stage O (M.succ α) x ↔ Stage O α x ∨ (Valid x ∧ Force (Stage O α) x) := by
  constructor
  · intro h
    obtain ⟨v,l|⟨b,g,t⟩⟩ := unfold_stage h
    · exact .inl ((stage_eq o _ _).mpr ⟨v,.inl l⟩)
    rcases (succ_mem α b).mp g with rfl|d
    · exact .inr ⟨v,t⟩
    exact .inl ((stage_eq o _ _).mpr ⟨v,.inr ⟨b,d,t⟩⟩)
  rintro (h|⟨v,t⟩)
  · exact stage_mono (succ_ord o) ((succ_mem _ _).mpr (.inl rfl)) h
  exact (stage_eq (succ_ord o) _ _).mpr ⟨v,.inr ⟨α,(succ_mem _ _).mpr (.inl rfl),t⟩⟩

theorem limit_stage (o : M.Ordinal α) (z : M.mem M.empty α)
    (s : ∀ b, M.mem b α → M.mem (M.succ b) α) (O : M.obj) (x : N M) :
    Stage O α x ↔ ∃ b, M.mem b α ∧ Stage O b x := by
  constructor
  · intro h
    obtain ⟨v,l|⟨b,g,t⟩⟩ := unfold_stage h
    · exact ⟨_,z,(zero_stage _ _).mpr l⟩
    exact ⟨_,s _ g,(successor (below o g) _ _).mpr (.inr ⟨v,t⟩)⟩
  exact fun ⟨_,g,t⟩ => stage_mono o g t

def Recurs (O α G : M.obj) := ∀ a, M.mem a α → ∀ x : N M,
  Cell G a x ↔ Valid x ∧ (Hit O x ∨ ∃ b, M.mem b a ∧ Force (Cell G b) x)

theorem recursion (o : M.Ordinal α) (O : M.obj) :
    ∃ G, TableAt O α G ∧ Recurs O α G := by
  obtain ⟨G,t⟩ := table_exists O α
  refine ⟨G,t,fun a h x => ?_⟩
  rw [t.readback,and_iff_right h,stage_eq (below o h)]
  apply and_congr Iff.rfl
  apply or_congr Iff.rfl
  apply exists_congr
  intro b
  apply and_congr_right
  intro l
  have e : Cell G b = Stage O b :=
    funext fun i => propext ((t.readback b i).trans (and_iff_right (o.1 a h b l)))
  rw [e]

theorem recurs_unique {H : M.obj} (o : M.Ordinal α) (g : Recurs O α G) (h : Recurs O α H)
    (e : M.mem β α) (x : N M) : Cell G β x ↔ Cell H β x := by
  let B := fun a => ∃ i, ¬(Cell G a i ↔ Cell H a i)
  have d : D (base M) B := by
    apply D.exN
    let n := Num.norm (V.last (base M))
    let a := (V.root M).up
    exact ((cellD (V.const G) a n).iff (cellD (V.const H) a n)).neg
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
  have r : Cell G b = Cell H b :=
    funext fun j => propext (not_not.mp fun v =>
      k _ y ((s b).mpr ⟨o.1 a l b y,j,v⟩))
  rw [r]

end Reach

end IU8111DC
