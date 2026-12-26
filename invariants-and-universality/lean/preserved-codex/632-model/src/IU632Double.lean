import IU632Sum
import IU632Lex

/-! Doubling ordinals in the membership model. The recursion is the least
internal relation containing limit diagonals and closed under (x,y) ↦
(x+1,y+2). Every limit initial segment is preserved. -/
namespace InvariantsUniversality.Chapter6.InternalJ
open IU16410 IU823FO Classical
noncomputable section
universe u
variable {M : Model.{u}} {κ α β : M.obj}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

namespace Double

def Lim (M : Model.{u}) (k : M.obj) := ∀ x, M.mem x k → M.mem (M.succ x) k

theorem irr (M : Model.{u}) (x : M.obj) : ¬ M.mem x x := by
  intro h
  have hx := (M.pair_spec x x x).mpr (.inl rfl)
  obtain ⟨a, ha, e⟩ := M.foundation (M.pair x x) (fun eq => M.empty_spec x (eq ▸ hx))
  obtain rfl : a = x := ((M.pair_spec _ _ _).mp ha).elim id id
  exact e _ h hx

theorem self_succ (M : Model.{u}) (x : M.obj) : M.mem x (M.succ x) :=
  (mem_succ M _ _).mpr (.inr rfl)

theorem inner (hk : M.Ordinal κ) (ha : M.mem α κ) : M.Ordinal α :=
  ⟨hk.2.1 _ ha, fun x hx => hk.2.1 _ (hk.1 _ ha x hx),
    fun x y hx hy => hk.2.2 _ _ (hk.1 _ ha x hx) (hk.1 _ ha y hy)⟩

theorem succ_inj (hk : M.Ordinal κ) (ha : M.mem α κ)
    (e : M.succ α = M.succ β) : α = β := by
  have le := (mem_succ M β α).mp (e ▸ self_succ M α)
  have ge := (mem_succ M α β).mp (e.symm ▸ self_succ M β)
  rcases le with lt|eq
  · rcases ge with gt|eq
    · exact (irr M α (hk.2.1 _ ha β gt α lt)).elim
    · exact eq.symm
  · exact eq

/-- The first element above α, when it exists, is its successor. -/
theorem last (hk : M.Ordinal κ) (ha : M.mem α κ) (hn : ¬ M.mem (M.succ α) κ) :
    ∀ y, M.mem y κ → y = α ∨ M.mem y α := by
  intro y hy
  rcases hk.2.2 _ _ hy ha with eq|lt|gt
  · exact .inl eq
  · exact .inr lt
  obtain ⟨T, hT⟩ := sep (M := M) κ (p := fun z => M.mem α z) (by fo)
  have ht := (hT y).mpr ⟨hy, gt⟩
  obtain ⟨z, hz, hmin⟩ := M.foundation T (fun e => M.empty_spec y (e ▸ ht))
  obtain ⟨hzk, haz⟩ := (hT z).mp hz
  have e : M.succ α = z := by
    apply M.ext
    intro i
    rw [mem_succ]
    constructor
    · rintro (hi|rfl)
      · exact hk.2.1 _ hzk _ haz _ hi
      · exact haz
    · intro hi
      have hi' := hk.1 _ hzk i hi
      rcases hk.2.2 i α hi' ha with eq|lt|gt
      · exact .inr eq
      · exact .inl lt
      · exact (hmin _ hi ((hT i).mpr ⟨hi', gt⟩)).elim
  exact (hn (e.symm ▸ hzk)).elim

theorem limit_or_succ (hk : M.Ordinal κ) :
    Lim M κ ∨ ∃ x, M.mem x κ ∧ κ = M.succ x := by
  by_cases h : Lim M κ
  · exact .inl h
  right
  unfold Lim at h
  obtain ⟨x, hx⟩ := not_forall.mp h
  obtain ⟨hx, hn⟩ := not_imp.mp hx
  refine ⟨x, hx, M.ext _ _ fun y => ?_⟩
  rw [mem_succ]
  exact ⟨fun hy => (last hk hx hn y hy).symm, fun t => t.elim (hk.1 _ hx _) (fun e => e.symm ▸ hx)⟩

theorem v_succ {Γ : Type u} {A : Ctx M Γ} {x : Γ → M.obj} (h : V A x) :
    V A (fun t => M.succ (x t)) := (h.pair (h.pair h)).su

theorem embed {A B : M.obj} {f : M.obj → M.obj} (d : V (base M) f)
    (hm : ∀ x, M.mem x A → M.mem (f x) B)
    (hi : ∀ x y, M.mem x A → M.mem y A → f x = f y → x = y) : Embeds M A B := by
  obtain ⟨g, hg, he⟩ := graph_exists_on (M := M) A (B := fun y => M.mem y B) d hm
  refine ⟨g, hg, fun x y hx hy e => hi x y hx hy ?_⟩
  rwa [read_spec hg (he x hx), read_spec hg (he y hy)] at e

theorem no_smaller (hk : InfiniteInitial M κ) (ha : M.mem α κ) : ¬ Embeds M κ α :=
  fun e => hk.2.2 α ha (schroeder
    (embed (V.root M) (hk.1.1 α ha) (fun _ _ _ _ h => h)) e)

/-- If κ had a last element, insert it at zero and shift the naturals. -/
theorem limit (hk : InfiniteInitial M κ) : Lim M κ := by
  intro x hx
  apply Classical.byContradiction
  intro hn
  have lastx := last hk.1 hx hn
  have omega (y) (hy : M.mem y M.omega) : M.mem y κ := by
    rcases hk.2.1 with e|e
    · rwa [e]
    · exact hk.1.1 _ e _ hy
  have before (y) (hy : M.mem y M.omega) : M.mem y x :=
    (lastx _ (omega y hy)).resolve_left fun e => hn (omega _ (M.infinity.1.2 _ (e ▸ hy)))
  let s := fun y => if M.mem y M.omega then M.succ y else if y = x then M.empty else y
  have d : V (base M) s := by
    unfold s
    repeat' first | with_reducible apply V.ite | with_reducible apply v_succ | fo1
  have maps (y) (hy : M.mem y κ) : M.mem (s y) x := by
    unfold s
    split
    next h => exact before _ (M.infinity.1.2 _ h)
    next =>
      split
      next => exact before _ M.infinity.1.1
      next e => exact (lastx y hy).resolve_left e
  have back (y) : (if M.mem (s y) M.omega then
      if s y = M.empty then x else M.sUnion (s y) else s y) = y := by
    unfold s
    split
    next hy =>
      have ne : M.succ y ≠ M.empty := fun e => M.empty_spec y (e ▸ self_succ M y)
      rw [ite_eq_left (M.infinity.1.2 _ hy), ite_eq_right ne]
      apply M.ext
      intro z
      rw [M.union_spec]
      constructor
      · rintro ⟨u, hu, hz⟩
        rcases (mem_succ M _ _).mp hu with hu|rfl
        · exact (nat_ordinal (M := M) ⟨y, hy⟩).1 _ hu _ hz
        · exact hz
      · exact fun hz => ⟨y, self_succ M _, hz⟩
    next =>
      split
      next e => rw [ite_eq_left M.infinity.1.1, ite_eq_left rfl, e]
      next => rfl
  apply no_smaller hk hx
  apply embed d maps
  intro y z _ _ e
  rw [← back y, ← back z, e]

def Closed (M : Model.{u}) (κ T : M.obj) :=
  (∀ x, M.mem x κ → Lim M x → M.mem (M.ordered x x) T) ∧
  (∀ x y, M.mem x κ → M.mem y κ → M.mem (M.ordered x y) T →
    M.mem (M.ordered (M.succ x) (M.succ (M.succ y))) T)

def R (M : Model.{u}) (κ x y : M.obj) := M.mem x κ ∧ M.mem y κ ∧
  ∀ T, Closed M κ T → M.mem (M.ordered x y) T

theorem d_R {Γ : Type u} {A : Ctx M Γ} {x y : Γ → M.obj} (κ : M.obj)
    (hx : V A x) (hy : V A y) : D A (fun t => R M κ (x t) (y t)) := by
  unfold R Closed Lim
  repeat' first | with_reducible apply v_succ | fo1

variable {x y z : M.obj}

theorem diag (hx : M.mem x κ) (h : Lim M x) : R M κ x x :=
  ⟨hx, hx, fun _ c => c.1 _ hx h⟩

theorem twice (hk : Lim M κ) (h : R M κ x y) : R M κ (M.succ x) (M.succ (M.succ y)) :=
  ⟨hk _ h.1, hk _ (hk _ h.2.1), fun t c => c.2 _ _ h.1 h.2.1 (h.2.2 t c)⟩

theorem pair_bound (hx : M.mem x κ) (hy : M.mem y κ) :
    M.mem (M.ordered x y) (M.power (M.power κ)) := by
  apply (M.power_spec _ _).mpr
  intro p hp
  rcases (M.pair_spec _ _ _).mp hp with rfl|rfl <;>
    apply (M.power_spec _ _).mpr <;> intro i hi <;>
    rcases (M.pair_spec _ _ _).mp hi with rfl|rfl <;> assumption

/-- Definable induction on the relation, by separation inside a double powerset. -/
theorem rel_ind (hk : Lim M κ) {P : M.obj → M.obj → Prop}
    (d : D (base M) (fun t => ∃ x y, t = M.ordered x y ∧ R M κ x y ∧ P x y))
    (ini : ∀ x, M.mem x κ → Lim M x → P x x)
    (inc : ∀ x y, R M κ x y → P x y → P (M.succ x) (M.succ (M.succ y)))
    (h : R M κ x y) : P x y := by
  obtain ⟨T, ht⟩ := sep (M.power (M.power κ)) d
  have eq (a b) : M.mem (M.ordered a b) T ↔ R M κ a b ∧ P a b := by
    rw [ht]
    constructor
    · rintro ⟨_, u, v, e, h⟩
      obtain ⟨rfl, rfl⟩ := op_inj (M := M) e
      exact h
    · exact fun r => ⟨pair_bound r.1.1 r.1.2.1, a, b, rfl, r⟩
  have c : Closed M κ T := by
    refine ⟨fun a ha hl => (eq _ _).mpr ⟨diag ha hl, ini _ ha hl⟩, ?_⟩
    intro a b _ _ t
    obtain ⟨u, v⟩ := (eq _ _).mp t
    exact (eq _ _).mpr ⟨twice hk u, inc _ _ u v⟩
  exact ((eq _ _).mp (h.2.2 T c)).2

theorem dest (hk : Lim M κ) (h : R M κ x y) :
    (Lim M x ∧ y = x) ∨
    ∃ a b, R M κ a b ∧ x = M.succ a ∧ y = M.succ (M.succ b) := by
  apply rel_ind hk (P := fun x y => (Lim M x ∧ y = x) ∨
    ∃ a b, R M κ a b ∧ x = M.succ a ∧ y = M.succ (M.succ b)) _ _ _ h
  · unfold Lim
    repeat' first | with_reducible apply d_R κ | with_reducible apply v_succ | fo1
  · exact fun _ _ hl => .inl ⟨hl, rfl⟩
  · exact fun a b u _ => .inr ⟨a, b, u, rfl, rfl⟩

theorem below (hk : Lim M κ) (hz : M.Ordinal z) (hl : Lim M z)
    (h : R M κ x y) (e : M.mem x z) : M.mem y z := by
  refine rel_ind hk (P := fun x y => M.mem x z → M.mem y z) ?_
    (fun _ _ _ t => t) ?_ h e
  · repeat' first | with_reducible apply d_R κ | fo1
  · exact fun a _ _ ih t => hl _ (hl _ (ih (hz.1 _ t a (self_succ M a))))

theorem ord_ind {P : M.obj → Prop} (hk : M.Ordinal κ) (d : D (base M) P)
    (step : ∀ a, M.mem a κ → (∀ b, M.mem b a → P b) → P a) (hx : M.mem x κ) : P x := by
  obtain ⟨T, hT⟩ := sep κ d.neg
  apply Classical.byContradiction
  intro hn
  have tx := (hT x).mpr ⟨hx, hn⟩
  obtain ⟨a, ha, e⟩ := M.foundation T (fun eq => M.empty_spec x (eq ▸ tx))
  obtain ⟨ha, hn⟩ := (hT _).mp ha
  exact hn (step a ha fun b hb => Classical.byContradiction fun n =>
    e b hb ((hT b).mpr ⟨hk.1 a ha b hb, n⟩))

theorem totalR (hk : InfiniteInitial M κ) (hx : M.mem x κ) : ∃ y, R M κ x y := by
  apply ord_ind (P := fun a => ∃ b, R M κ a b) hk.1 _ _ hx
  · repeat' first | with_reducible apply d_R κ | fo1
  intro a ha ih
  rcases limit_or_succ (inner hk.1 ha) with hl|⟨b, hb, rfl⟩
  · exact ⟨a, diag ha hl⟩
  · obtain ⟨z, hz⟩ := ih _ hb
    exact ⟨_, twice (limit hk) hz⟩

private theorem not_lim (M : Model.{u}) (a : M.obj) : ¬ Lim M (M.succ a) :=
  fun hl => irr M _ (hl _ (self_succ M a))

theorem uniq (hk : InfiniteInitial M κ) (h : R M κ x y) (g : R M κ x z) : y = z := by
  refine rel_ind (limit hk) (P := fun x y => ∀ z, R M κ x z → y = z) ?_ ?_ ?_ h z g
  · repeat' first | with_reducible apply d_R κ | fo1
  · intro a _ hl t hr
    rcases dest (limit hk) hr with ⟨_, e⟩|⟨u, _, _, e, _⟩
    · exact e.symm
    · exact (not_lim M u (e ▸ hl)).elim
  · intro a b r ih t hr
    rcases dest (limit hk) hr with ⟨hl, _⟩|⟨u, v, q, e, rfl⟩
    · exact (not_lim M a hl).elim
    obtain rfl := succ_inj hk.1 r.1 e
    rw [ih v q]

/-- Two successive slots below the next doubled value. -/
theorem strict {t : M.obj} (hk : InfiniteInitial M κ) (h : R M κ x y)
    (g : R M κ z t) (e : M.mem x z) : M.mem (M.succ y) t := by
  refine rel_ind (limit hk)
    (P := fun z t => ∀ x y, R M κ x y → M.mem x z → M.mem (M.succ y) t) ?_ ?_ ?_ g x y h e
  · repeat' first | with_reducible apply d_R κ | with_reducible apply v_succ | fo1
  · intro a ha hl x y r lt
    exact hl _ (below (limit hk) (inner hk.1 ha) hl r lt)
  · intro a b r ih x y q lt
    rcases (mem_succ M _ _).mp lt with u|rfl
    · exact (mem_succ M _ _).mpr (.inl ((mem_succ M _ _).mpr (.inl (ih x y q u))))
    · rw [uniq hk q r]
      exact self_succ M _

def even (M : Model.{u}) (κ a : M.obj) := pick M.empty (R M κ a)

theorem even_spec (hk : InfiniteInitial M κ) (hx : M.mem x κ) : R M κ x (even M κ x) := by
  obtain ⟨y, hy⟩ := totalR hk hx
  rw [even, pick_spec (p := R M κ x) hy (fun z hz => uniq hk hz hy)]
  exact hy

theorem v_even {Γ : Type u} {A : Ctx M Γ} {x : Γ → M.obj} (κ : M.obj) (h : V A x) :
    V A (fun t => even M κ (x t)) :=
  V.pick (r := fun t => R M κ (x t)) (V.const _) (d_R κ h.up (V.last _))

def SlotOf (M : Model.{u}) (κ x i : M.obj) :=
  i = even M κ x ∨ i = M.succ (even M κ x)

theorem lower {i : M.obj} (hk : InfiniteInitial M κ) (hy : M.mem y κ)
    (lt : M.mem x y) (hs : SlotOf M κ x i) : M.mem i (even M κ y) := by
  have r := even_spec hk hy
  have h := strict hk (even_spec hk (hk.1.1 _ hy _ lt)) r lt
  rcases hs with rfl|rfl
  · exact hk.1.2.1 _ r.2.1 _ h _ (self_succ M _)
  · exact h

theorem outside {i : M.obj} (hk : InfiniteInitial M κ) (hx : M.mem x κ)
    (hs : SlotOf M κ x i) : ¬ M.mem i (even M κ x) := by
  rcases hs with rfl|rfl
  · exact irr M _
  · exact fun h => irr M _ (hk.1.2.1 _ (even_spec hk hx).2.1 _ h _ (self_succ M _))

theorem same_slot {i : M.obj} (hk : InfiniteInitial M κ) (hx : M.mem x κ) (hy : M.mem y κ)
    (h : SlotOf M κ x i) (g : SlotOf M κ y i) : x = y := by
  rcases hk.1.2.2 _ _ hx hy with e|lt|gt
  · exact e
  · exact (outside hk hy g (lower hk hy lt h)).elim
  · exact (outside hk hx h (lower hk hx gt g)).elim

end Double

/-- Two bounded tagged parts inject below a single member of κ. -/
theorem no_double (hk : InfiniteInitial M κ) (ha : M.mem α κ) (hb : M.mem β κ) :
    ¬ Embeds M κ (tagged M α β) := by
  obtain ⟨δ, hd, sa, sb⟩ : ∃ δ, M.mem δ κ ∧ M.sub α δ ∧ M.sub β δ := by
    rcases hk.1.2.2 _ _ ha hb with rfl|lt|gt
    · exact ⟨_, ha, fun _ h => h, fun _ h => h⟩
    · exact ⟨_, hb, hk.1.2.1 _ hb _ lt, fun _ h => h⟩
    · exact ⟨_, ha, fun _ h => h, hk.1.2.1 _ ha _ gt⟩
  let R := fun z v => ∃ x, M.mem x δ ∧
    ((z = leftTag M x ∧ v = Double.even M κ x) ∨
      (z = rightTag M x ∧ v = M.succ (Double.even M κ x)))
  let F := fun z => pick M.empty (R z)
  have code (z) (hz : M.mem z (tagged M α β)) : ∃ x, M.mem x δ ∧
      Double.SlotOf M κ x (F z) ∧
      z = (if F z = Double.even M κ x then leftTag M x else rightTag M x) := by
    rcases (mem_tagged M _ _ _).mp hz with ⟨x, hx, rfl⟩|⟨x, hx, rfl⟩
    · have e : F (leftTag M x) = Double.even M κ x := by
        apply pick_spec (p := R (leftTag M x)) ⟨x, sa _ hx, .inl ⟨rfl, rfl⟩⟩
        rintro _ ⟨y, _, ⟨e, rfl⟩|⟨e, rfl⟩⟩
        · rw [(op_inj (M := M) e).2]
        · exact (tags_ne M _ _ e).elim
      exact ⟨x, sa _ hx, .inl e, (ite_eq_left e).symm⟩
    · have e : F (rightTag M x) = M.succ (Double.even M κ x) := by
        apply pick_spec (p := R (rightTag M x)) ⟨x, sb _ hx, .inr ⟨rfl, rfl⟩⟩
        rintro _ ⟨y, _, ⟨e, rfl⟩|⟨e, rfl⟩⟩
        · exact (tags_ne M _ _ e.symm).elim
        · rw [(op_inj (M := M) e).2]
      have ne : F (rightTag M x) ≠ Double.even M κ x :=
        fun u => Double.irr M _ (e.symm.trans u ▸ Double.self_succ M (Double.even M κ x))
      exact ⟨x, sb _ hx, .inr e, (ite_eq_right ne).symm⟩
  rintro ⟨f, hf, hinj⟩
  have typed (x) (hx : M.mem x κ) : M.mem (read M f x) (tagged M α β) := by
    obtain ⟨v, ⟨hv, e⟩, _⟩ := hf.2 x hx
    rwa [read_spec hf e]
  have df : V (base M) (fun x => F (read M f x)) := by
    unfold F
    apply V.pick (r := fun x => R (read M f x)) (V.const _)
    unfold R leftTag rightTag
    repeat' first | with_reducible apply Double.v_even κ | with_reducible apply Double.v_succ | fo1
  apply Double.no_smaller hk (Double.even_spec hk hd).2.1
  apply Double.embed df
  · intro x hx
    obtain ⟨a, h, e, _⟩ := code _ (typed x hx)
    exact Double.lower hk hd h e
  · intro x y hx hy e
    obtain ⟨a, u, p, v⟩ := code _ (typed x hx)
    obtain ⟨b, r, q, w⟩ := code _ (typed y hy)
    rw [e] at p v
    obtain rfl := Double.same_slot hk (hk.1.1 _ hd _ u) (hk.1.1 _ hd _ r) p q
    exact hinj _ _ hx hy (v.trans w.symm)

end
end InvariantsUniversality.Chapter6.InternalJ
