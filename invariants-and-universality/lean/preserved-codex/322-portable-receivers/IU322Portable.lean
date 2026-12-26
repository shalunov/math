import CanonicalEquivalences
import IU321BorelShape

/-! # Fifteen equality rules for unordered pairs, §3.2.2

The classification uses the actual CE quotient system and the public IU321
same-copy mixed test. The input IU321.OrdinalCopy to the ordinary ZFC
reduction and the unary block decomposition for arbitrary further thinning
remain separate §3.1.1 obligations. There is no internal AD interpretation here.
-/

/-! ## Pair keys on the actual countable-set carriers -/

section
open Set Function
open scoped Classical
noncomputable section
namespace IU322

abbrev P := Fin 2 ↪ IU321.Xh
abbrev D := Fin 2 ↪ IU321.X
abbrev Rule := (Fin 4 × Fin 3) ⊕ Fin 3

def flip {α : Type*} (p : Fin 2 ↪ α) : Fin 2 ↪ α :=
  (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans p

@[simp] theorem flip_zero {α : Type*} (p : Fin 2 ↪ α) : flip p 0 = p 1 := by
  change p (Equiv.swap (0 : Fin 2) 1 0) = _
  rw [Equiv.swap_apply_left]

@[simp] theorem flip_one {α : Type*} (p : Fin 2 ↪ α) : flip p 1 = p 0 := by
  change p (Equiv.swap (0 : Fin 2) 1 1) = _
  rw [Equiv.swap_apply_right]

inductive Datum where
  | star
  | one (s : Set CE.C)
  | ordered (a b : Set CE.C)
  | unordered (s : Set (Set CE.C))

def cData (i : Fin 4) (a b : Set CE.C) : Datum :=
  if i = 0 then .star else if i = 1 then .one a else if i = 2 then .one b else .ordered a b

def sData (j : Fin 3) (a b : Set CE.C) : Datum :=
  if j = 0 then .star else if j = 1 then .one (a ∩ b) else .unordered {a,b}

def cIndex : Rule → Fin 4
  | .inl p => p.1
  | .inr i => i.castSucc

def sIndex : Rule → Fin 3
  | .inl p => p.2
  | .inr i => if i = 0 then 0 else 1

def separate : Rule → Bool
  | .inl _ => true
  | .inr _ => false

def key (r : Rule) (p : P) : Bool × Datum :=
  let a := (p 0).1
  let b := (p 1).1
  if a ⊆ b then (false, cData (cIndex r) a b)
  else if b ⊆ a then (false, cData (cIndex r) b a)
  else (separate r, sData (sIndex r) a b)

theorem fifteen : Nat.card Rule = 15 := by
  rw [Nat.card_eq_fintype_card]
  simp [Rule]

end IU322
end
end

/-! ## The tagged shapes and the bridge between the public presentations -/

section
open Set Function
open scoped Classical
noncomputable section
namespace IU322

def line : CE.Shape Unit where
  tag := ()
  arity := 2
  cols := {u | 0 ∈ u → 1 ∈ u}
  bot_mem := fun h => h.elim
  top_mem := fun _ => mem_univ _
  meet_mem h k p := ⟨h p.1, k p.2⟩

def box : CE.Shape Unit where
  tag := ()
  arity := 2
  cols := univ
  bot_mem := mem_univ _
  top_mem := mem_univ _
  meet_mem _ _ := mem_univ _

instance : NeZero line.arity := (inferInstance : NeZero 2)
instance : NeZero box.arity := (inferInstance : NeZero 2)

def mid : line.E := ⟨{1}, fun h => (show (0 : Fin 2) ≠ 1 by decide) h |>.elim⟩
def west : box.E := ⟨{0}, mem_univ _⟩
def east : box.E := ⟨{1}, mem_univ _⟩

theorem two_ext {a b : Set (Fin 2)} (h : 0 ∈ a ↔ 0 ∈ b) (k : 1 ∈ a ↔ 1 ∈ b) : a = b := by
  ext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact h
  · exact k

theorem four (a : Set (Fin 2)) :
    a = ∅ ∨ a = {0} ∨ a = {1} ∨ a = univ := by
  by_cases h : 0 ∈ a <;> by_cases k : 1 ∈ a
  · exact .inr (.inr (.inr (two_ext (by simp [h]) (by simp [k]))))
  · exact .inr (.inl (two_ext (by simp [h]) (by simp [k])))
  · exact .inr (.inr (.inl (two_ext (by simp [h]) (by simp [k]))))
  · exact .inl (two_ext (by simp [h]) (by simp [k]))

theorem line_cases (a : line.E) : a = ⊥ ∨ a = mid ∨ a = ⊤ := by
  rcases four a.val with h|h|h|h
  · exact Or.inl (Subtype.ext h)
  · have k : (0 : Fin 2) ∈ a.val → (1 : Fin 2) ∈ a.val := a.property
    rw [h] at k
    exact (show (1 : Fin 2) ≠ 0 by decide) (k rfl) |>.elim
  · exact .inr (.inl (Subtype.ext h))
  · exact .inr (.inr (Subtype.ext h))

theorem box_cases (a : box.E) : a = ⊥ ∨ a = west ∨ a = east ∨ a = ⊤ := by
  rcases four a.val with h|h|h|h
  · exact Or.inl (Subtype.ext h)
  · exact .inr (.inl (Subtype.ext h))
  · exact .inr (.inr (.inl (Subtype.ext h)))
  · exact .inr (.inr (.inr (Subtype.ext h)))

theorem shape_bridge {ι : Type} (s : ι → IU321.Xh) :
    CE.sh s = IU321.shape s := by
  ext a
  constructor
  · exact fun ha => ha _ (IU321.bottom_mem s) (IU321.top_mem s)
      (fun _ _ => IU321.inter_mem) (IU321.column_mem s)
  · intro ha u hb ht hm hc
    rcases ha with rfl | ⟨d,rfl⟩
    · exact hb
    induction d using Finset.induction_on with
    | empty =>
      have e : IU321.block s ∅ = univ := by ext; simp [IU321.block]
      rwa [e]
    | @insert r d _ ih =>
      have e : IU321.block s (insert r d) = IU321.column s r ∩ IU321.block s d := by
        ext; simp [IU321.block]
      rw [e]
      exact hm _ _ (hc r) ih

def Asc (p : P) : Prop := (p 0).1 ⊆ (p 1).1
def Inc (p : P) : Prop := ¬ (p 0).1 ⊆ (p 1).1 ∧ ¬ (p 1).1 ⊆ (p 0).1

theorem strict {p : P} (h : Asc p) : ¬ (p 1).1 ⊆ (p 0).1 :=
  fun k => (show (0 : Fin 2) ≠ 1 by decide) (p.injective (Subtype.ext (Subset.antisymm h k)))

theorem col_east {p : P} (h : ¬ (p 1).1 ⊆ (p 0).1) :
    ∃ r, IU321.column p r = {1} := by
  obtain ⟨r,hr,hn⟩ := not_subset.mp h
  exact ⟨r,two_ext (by simp [IU321.column, hn]) (by simp [IU321.column, hr])⟩

theorem col_west {p : P} (h : ¬ (p 0).1 ⊆ (p 1).1) :
    ∃ r, IU321.column p r = {0} := by
  obtain ⟨r,hr,hn⟩ := not_subset.mp h
  exact ⟨r,two_ext (by simp [IU321.column, hr]) (by simp [IU321.column, hn])⟩

theorem line_exact (p : P) (h : Asc p) : CE.sh p = line.cols := by
  rw [shape_bridge]
  ext a
  constructor
  · rintro (rfl|⟨d,rfl⟩)
    · exact line.bot_mem
    · exact fun k r hr => h (k r hr)
  · intro ha
    obtain ⟨r,hr⟩ := col_east (strict h)
    have aux := IU321.column_mem p r
    rw [hr] at aux
    rcases line_cases ⟨a,ha⟩ with k|k|k
    · rw [show a = ∅ from congrArg Subtype.val k]; exact IU321.bottom_mem _
    · rw [show a = {1} from congrArg Subtype.val k]; exact aux
    · rw [show a = univ from congrArg Subtype.val k]; exact IU321.top_mem _

theorem box_exact (p : P) (h : Inc p) : CE.sh p = box.cols := by
  rw [shape_bridge]
  ext a
  refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
  rcases four a with rfl|rfl|rfl|rfl
  · exact IU321.bottom_mem _
  · obtain ⟨r,hr⟩ := col_west h.1
    rw [← hr]; exact IU321.column_mem _ _
  · obtain ⟨r,hr⟩ := col_east h.2
    rw [← hr]; exact IU321.column_mem _ _
  · exact IU321.top_mem _

def cx (p : P) (h : Asc p) : CE.X line :=
  CE.X.ofRows (fun i => (p i).1) (fun i => (p i).2) (line_exact p h)
def sx (p : P) (h : Inc p) : CE.X box :=
  CE.X.ofRows (fun i => (p i).1) (fun i => (p i).2) (box_exact p h)

def total {Y : Type*} (f : D → Y) : CE.Family (fun _ : Unit => 2) (Option Y) :=
  fun _ s => if h : Injective s then some (f ⟨s,h⟩) else none

theorem total_eval {Y : Type*} (f : D → Y) (e : IU321.Xh ↪ IU321.X) (p : P) :
    total f () (e ∘ p) = some (f (p.trans e)) := by
  unfold total
  rw [dite_eq_left (e.injective.comp p.injective)]
  rfl

theorem bridge {Y : Type*} (f : D → Y) (e : IU321.Xh ↪ IU321.X)
    (h : IU321.MixedOn (fun _ : Unit => 2) (fun _ => f) e) : CE.Tests (total f) e := by
  intro i j k π _ u v hu hv huv
  let l := fun a : Fin 2 => π (.inl a)
  let r := fun a : Fin 2 => π (.inr a)
  change total f () (e ∘ u ∘ l) = total f () (e ∘ u ∘ r) ↔
    total f () (e ∘ v ∘ l) = total f () (e ∘ v ∘ r)
  by_cases hl : Injective l
  · by_cases hr : Injective r
    · let L : Fin 2 ↪ Fin k := ⟨l,hl⟩
      let R : Fin 2 ↪ Fin k := ⟨r,hr⟩
      let U : Fin k ↪ IU321.Xh := ⟨u,hu⟩
      let V : Fin k ↪ IU321.Xh := ⟨v,hv⟩
      have hs := h () () (L.trans U) (L.trans V) (R.trans U) (R.trans V)
      have a : IU321.joint (L.trans U) (R.trans U) = u ∘ π := by funext t; cases t <;> rfl
      have b : IU321.joint (L.trans V) (R.trans V) = v ∘ π := by funext t; cases t <;> rfl
      simp only [total, dite_eq_left (e.injective.comp (hu.comp hl)),
        dite_eq_left (e.injective.comp (hu.comp hr)), dite_eq_left (e.injective.comp (hv.comp hl)),
        dite_eq_left (e.injective.comp (hv.comp hr)), Option.some.injEq]
      apply hs
      rw [a,b,IU321.shape_pullback,IU321.shape_pullback,← shape_bridge,← shape_bridge,huv]
    · simp [total, e.injective.of_comp_iff, hu.of_comp_iff, hv.of_comp_iff, hl, hr]
  · simp [total, e.injective.of_comp_iff, hu.of_comp_iff, hv.of_comp_iff, hl]

end IU322
end
end

/-! ## Quotients and isomorphisms -/

section
open Set Function
open scoped Classical
noncomputable section
namespace IU322

variable {T U : CE.Shape Unit}

theorem trivial_q (M : CE.Obj T) (h : (⊥ : M.Q) = ⊤) (z : M.Q) : z = ⊥ := by
  calc
    z = z ⊓ ⊤ := (M.laws.2.2.2.2 z).symm
    _ = ⊥ ⊓ z := by rw [← h, M.laws.2.1]
    _ = ⊥ := M.laws.2.2.2.1 z

theorem fixed_bot {M : CE.Obj T} {N : CE.Obj U} (s : M.Iso N) {a : M.Q} :
    s.e a = ⊥ ↔ a = ⊥ := by rw [← s.bot, s.e.injective.eq_iff]

theorem fixed_top {M : CE.Obj T} {N : CE.Obj U} (s : M.Iso N) {a : M.Q} :
    s.e a = ⊤ ↔ a = ⊤ := by rw [← s.top, s.e.injective.eq_iff]

theorem line_values (M : CE.Obj line) (z : M.Q) :
    z = ⊥ ∨ z = M.q mid ∨ z = ⊤ := by
  obtain ⟨a,rfl⟩ := M.onto z
  rcases line_cases a with rfl|rfl|rfl
  · exact .inl M.map_bot
  · exact .inr (.inl rfl)
  · exact .inr (.inr M.map_top)

theorem box_values (M : CE.Obj box) (z : M.Q) :
    z = ⊥ ∨ z = M.q west ∨ z = M.q east ∨ z = ⊤ := by
  obtain ⟨a,rfl⟩ := M.onto z
  rcases box_cases a with rfl|rfl|rfl|rfl
  · exact .inl M.map_bot
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr M.map_top))

theorem line_rigid (M : CE.Obj line) (s : M.Iso M) (z : M.Q) : s.e z = z := by
  rcases line_values M z with rfl|rfl|rfl
  · exact s.bot
  · rcases line_values M (s.e (M.q mid)) with h|h|h
    · exact h.trans ((fixed_bot s).mp h).symm
    · exact h
    · exact h.trans ((fixed_top s).mp h).symm
  · exact s.top

inductive CK (M : CE.Obj line) : Fin 4 → Prop
  | star (h : (⊥ : M.Q) = ⊤) : CK M 0
  | small (ne : (⊥ : M.Q) ≠ ⊤) (m : M.q mid = ⊥) : CK M 1
  | large (ne : (⊥ : M.Q) ≠ ⊤) (m : M.q mid = ⊤) : CK M 2
  | pair (inj : Injective M.q) : CK M 3

inductive SK (M : CE.Obj box) : Fin 3 → Prop
  | star (h : (⊥ : M.Q) = ⊤) : SK M 0
  | meet (ne : (⊥ : M.Q) ≠ ⊤) (l : M.q west = ⊥) (r : M.q east = ⊥) : SK M 1
  | pair (inj : Injective M.q) : SK M 2

theorem line_quotients (M : CE.Obj line) : ∃ i, CK M i := by
  by_cases h : (⊥ : M.Q) = ⊤
  · exact ⟨0,.star h⟩
  by_cases l : M.q mid = ⊥
  · exact ⟨1,.small h l⟩
  by_cases t : M.q mid = ⊤
  · exact ⟨2,.large h t⟩
  refine ⟨3,.pair ?_⟩
  intro a b e
  rcases line_cases a with rfl|rfl|rfl <;> rcases line_cases b with rfl|rfl|rfl <;>
    first | rfl | (try simp only [M.map_bot, M.map_top] at e)
  all_goals have es := e.symm; contradiction

def HasSwap (G : CE.System Unit) : Prop :=
  ∃ s : (G.M box).Iso (G.M box), G.allow s ∧
    s.e ((G.M box).q west) = (G.M box).q east ∧ s.e ((G.M box).q east) = (G.M box).q west

theorem atoms_meet (M : CE.Obj box) : M.q west ⊓ M.q east = ⊥ := by
  have e : west ⊓ east = (⊥ : box.E) := by
    apply Subtype.ext
    change ({0} : Set (Fin 2)) ∩ {1} = ∅
    exact two_ext (by simp) (by simp)
  rw [← M.map_inf, e, M.map_bot]

theorem atoms_equal (M : CE.Obj box) (h : M.q west = M.q east) : M.q west = ⊥ := by
  have e := atoms_meet M
  rw [← h, M.laws.1] at e
  exact e

theorem box_quotients (G : CE.System Unit) (hs : HasSwap G) : ∃ j, SK (G.M box) j := by
  let M := G.M box
  obtain ⟨s,_,sl,sr⟩ := hs
  change s.e (M.q west) = M.q east at sl
  change s.e (M.q east) = M.q west at sr
  by_cases h : (⊥ : M.Q) = ⊤
  · exact ⟨0,.star h⟩
  by_cases l : M.q west = ⊥
  · exact ⟨1,.meet h l (sl.symm.trans ((congrArg s.e l).trans s.bot))⟩
  have r : M.q east ≠ ⊥ := fun e => l (sr.symm.trans ((congrArg s.e e).trans s.bot))
  have d : M.q west ≠ M.q east := fun e => l (atoms_equal M e)
  have u : M.q west ≠ ⊤ := fun e => d (e.trans
    (sl.symm.trans ((congrArg s.e e).trans s.top)).symm)
  have v : M.q east ≠ ⊤ := fun e => u (sr.symm.trans ((congrArg s.e e).trans s.top))
  change ∃ j, SK M j
  refine ⟨2,.pair ?_⟩
  intro a b e
  rcases box_cases a with rfl|rfl|rfl|rfl <;> rcases box_cases b with rfl|rfl|rfl|rfl <;>
    first | rfl | (try simp only [M.map_bot, M.map_top] at e)
  all_goals have es := e.symm; contradiction

theorem box_auto (M : CE.Obj box) (s : M.Iso M) :
    (s.e (M.q west) = M.q west ∧ s.e (M.q east) = M.q east) ∨
    (s.e (M.q west) = M.q east ∧ s.e (M.q east) = M.q west) := by
  have moves (a : M.Q) (h : s.e a ≠ a) : s.e a = M.q west ∨ s.e a = M.q east := by
    rcases box_values M (s.e a) with e|e|e|e
    · exact (h (e.trans ((fixed_bot s).mp e).symm)).elim
    · exact .inl e
    · exact .inr e
    · exact (h (e.trans ((fixed_top s).mp e).symm)).elim
  by_cases w : s.e (M.q west) = M.q west
  · by_cases e : s.e (M.q east) = M.q east
    · exact .inl ⟨w,e⟩
    have he := (moves _ e).resolve_right e
    exact .inl ⟨w, he.trans (s.e.injective (w.trans he.symm))⟩
  · have hw := (moves _ w).resolve_left w
    by_cases e : s.e (M.q east) = M.q east
    · exact (w (hw.trans (s.e.injective (e.trans hw.symm)))).elim
    exact .inr ⟨hw,(moves _ e).resolve_right e⟩

theorem line_total (M : CE.Obj line) (a b : M.Q) : a ⊓ b = a ∨ a ⊓ b = b := by
  rcases line_values M a with rfl|rfl|rfl
  · exact Or.inl (M.laws.2.2.2.1 _)
  · rcases line_values M b with rfl|rfl|rfl
    · exact Or.inr ((M.laws.2.1 _ _).trans (M.laws.2.2.2.1 _))
    · exact Or.inl (M.laws.1 _)
    · exact Or.inl (M.laws.2.2.2.2 _)
  · exact Or.inr ((M.laws.2.1 _ _).trans (M.laws.2.2.2.2 _))

theorem mixed_bounds {M : CE.Obj line} {N : CE.Obj box}
    (s : M.Iso N) (swap : N.Iso N) (w : swap.e (N.q west) = N.q east)
    (e : swap.e (N.q east) = N.q west) :
    N.q west = ⊥ ∧ N.q east = ⊥ := by
  obtain ⟨a,ha⟩ := s.e.surjective (N.q west)
  obtain ⟨b,hb⟩ := s.e.surjective (N.q east)
  have k : s.e (a ⊓ b) = ⊥ := by rw [s.meet, ha, hb, atoms_meet]
  rcases line_total M a b with h|h
  · rw [h,ha] at k
    exact ⟨k, w.symm.trans ((congrArg swap.e k).trans swap.bot)⟩
  · rw [h,hb] at k
    exact ⟨e.symm.trans ((congrArg swap.e k).trans swap.bot), k⟩

theorem mixed_unique (G : CE.System Unit) (hs : HasSwap G)
    (s t : (G.M line).Iso (G.M box)) : s = t :=
  CE.Obj.Iso.ext fun z => by
    obtain ⟨a,_,w,e⟩ := hs
    obtain ⟨l,r⟩ := mixed_bounds s a w e
    rcases box_values _ (s.e z) with h|h|h|h
    · rw [s.e.injective (h.trans s.bot.symm), s.bot,t.bot]
    · rw [s.e.injective ((h.trans l).trans s.bot.symm), s.bot,t.bot]
    · rw [s.e.injective ((h.trans r).trans s.bot.symm), s.bot,t.bot]
    · rw [s.e.injective (h.trans s.top.symm), s.top,t.top]

theorem mixed_indices (G : CE.System Unit) (hs : HasSwap G)
    (s : (G.M line).Iso (G.M box)) :
    ∃ i : Fin 3, CK (G.M line) i.castSucc ∧ SK (G.M box) (if i = 0 then 0 else 1) := by
  obtain ⟨a,_,w,e⟩ := hs
  obtain ⟨l,r⟩ := mixed_bounds s a w e
  by_cases h : (⊥ : (G.M line).Q) = ⊤
  · exact ⟨0,.star h,.star (s.bot.symm.trans ((congrArg s.e h).trans s.top))⟩
  have hn : (⊥ : (G.M box).Q) ≠ ⊤ := fun k =>
    h (s.e.injective (s.bot.trans (k.trans s.top.symm)))
  have m : (G.M line).q mid = ⊥ ∨ (G.M line).q mid = ⊤ := by
    rcases box_values _ (s.e ((G.M line).q mid)) with k|k|k|k
    · exact .inl ((fixed_bot s).mp k)
    · exact .inl ((fixed_bot s).mp (k.trans l))
    · exact .inl ((fixed_bot s).mp (k.trans r))
    · exact .inr ((fixed_top s).mp k)
  rcases m with k|k
  · exact ⟨1,.small h k,.meet hn l r⟩
  · exact ⟨2,.large h k,.meet hn l r⟩

end IU322
end
end

/-! ## Reading the retained sets -/

section
open Set Function
open scoped Classical
noncomputable section
namespace IU322
variable {A B : CE.Shape Unit} {G : CE.System Unit}

def bit (M : CE.Obj A) (a : Set CE.C) : CE.C → M.Q :=
  fun r => if r ∈ a then ⊤ else ⊥

theorem bit_iso {M : CE.Obj A} {N : CE.Obj B} (s : M.Iso N) (a : Set CE.C) :
    s.e ∘ bit M a = bit N a := by
  funext r
  simp only [comp_apply,bit]
  split <;> first | exact s.top | exact s.bot

theorem bit_eq {M : CE.Obj A} (ne : (⊥ : M.Q) ≠ ⊤) (a b : Set CE.C) :
    bit M b = bit M a ↔ a = b := by
  refine ⟨fun h => Set.ext fun r => ?_, by rintro rfl; rfl⟩
  have e := congrFun h r
  unfold bit at e
  split_ifs at e <;> first | contradiction | exact (ne e.symm).elim | tauto

theorem small_read (M : CE.Obj line) (h : M.q mid = ⊥) (x : CE.X line) :
    M.q ∘ x.col = bit M (x.row 0) := by
  funext r
  change M.q (x.col r) = if (0 : Fin 2) ∈ (x.col r).val then ⊤ else ⊥
  rcases line_cases (x.col r) with e|e|e <;> rw [e]
  · rw [ite_eq_right (fun h => h.elim)]; exact M.map_bot
  · rw [ite_eq_right (show (0 : Fin 2) ∉ mid.val from (show (0 : Fin 2) ≠ 1 by decide))]; exact h
  · rw [ite_eq_left (show (0 : Fin 2) ∈ (⊤ : line.E).val from mem_univ _)]; exact M.map_top

theorem large_read (M : CE.Obj line) (h : M.q mid = ⊤) (x : CE.X line) :
    M.q ∘ x.col = bit M (x.row 1) := by
  funext r
  change M.q (x.col r) = if (1 : Fin 2) ∈ (x.col r).val then ⊤ else ⊥
  rcases line_cases (x.col r) with e|e|e <;> rw [e]
  · rw [ite_eq_right (fun h => h.elim)]; exact M.map_bot
  · rw [ite_eq_left (show (1 : Fin 2) ∈ mid.val from rfl)]; exact h
  · rw [ite_eq_left (show (1 : Fin 2) ∈ (⊤ : line.E).val from mem_univ _)]; exact M.map_top

theorem meet_read (M : CE.Obj box) (l : M.q west = ⊥) (k : M.q east = ⊥) (x : CE.X box) :
    M.q ∘ x.col = bit M (x.row 0 ∩ x.row 1) := by
  funext r
  simp only [bit, comp_apply, Set.mem_inter_iff, CE.X.row, Set.mem_ofPred_eq]
  rcases box_cases (x.col r) with e|e|e|e <;> rw [e]
  · rw [ite_eq_right (fun h => h.1.elim)]; exact M.map_bot
  · rw [ite_eq_right (fun h => (show (1 : Fin 2) ≠ 0 by decide) h.2)]; exact l
  · rw [ite_eq_right (fun h => (show (0 : Fin 2) ≠ 1 by decide) h.1)]; exact k
  · rw [ite_eq_left ⟨mem_univ _,mem_univ _⟩]; exact M.map_top

theorem match_bit {x : CE.X A} {y : CE.X B} {a b : Set CE.C}
    (ne : (⊥ : (G.M B).Q) ≠ ⊤)
    (hx : (G.M A).q ∘ x.col = bit (G.M A) a) (hy : (G.M B).q ∘ y.col = bit (G.M B) b)
    (s : (G.M A).Iso (G.M B)) (hs : G.allow s) :
    G.matchOn x y ↔ a = b := by
  have eq (t : (G.M A).Iso (G.M B)) :
      (G.M B).q ∘ y.col = t.e ∘ (G.M A).q ∘ x.col ↔ a = b := by
    rw [hx,hy,bit_iso,bit_eq ne]
  exact ⟨fun ⟨t,_,h⟩ => (eq t).mp h, fun h => ⟨s,hs,(eq s).mpr h⟩⟩

theorem match_star {x : CE.X A} {y : CE.X B} (h : (⊥ : (G.M B).Q) = ⊤)
    (s : (G.M A).Iso (G.M B)) (hs : G.allow s) : G.matchOn x y :=
  ⟨s,hs,funext fun _ => (trivial_q _ h _).trans (trivial_q _ h _).symm⟩

theorem line_match (x y : CE.X line) {i : Fin 4} (h : CK (G.M line) i) :
    G.matchOn x y ↔ cData i (x.row 0) (x.row 1) = cData i (y.row 0) (y.row 1) := by
  cases h with
  | star h => exact iff_of_true (match_star h _ (G.id line)) rfl
  | small ne m =>
    simpa [cData] using match_bit ne (small_read _ m x) (small_read _ m y) _ (G.id line)
  | large ne m =>
    simpa [cData] using match_bit ne (large_read _ m x) (large_read _ m y) _ (G.id line)
  | pair inj =>
    simp [cData]
    constructor
    · rintro ⟨s,_,e⟩
      have col (r : CE.C) : y.col r = x.col r :=
        inj ((congrFun e r).trans (line_rigid _ s _))
      have row (k : Fin 2) : x.row k = y.row k :=
        Set.ext fun r => by change k ∈ (x.col r).val ↔ k ∈ (y.col r).val; rw [col]
      exact ⟨row 0,row 1⟩
    · rintro ⟨h,k⟩
      refine ⟨_,G.id line,funext fun r => congrArg (G.M line).q (Subtype.ext ?_)⟩
      exact two_ext (Set.ext_iff.mp h.symm r) (Set.ext_iff.mp k.symm r)

def turn (u : box.E) : box.E := ⟨Equiv.swap (0 : Fin 2) 1 ⁻¹' u.val, mem_univ _⟩

theorem turn_zero (u : box.E) : (0 : Fin 2) ∈ (turn u).val ↔ (1 : Fin 2) ∈ u.val := by
  change Equiv.swap (0 : Fin 2) 1 0 ∈ u.val ↔ _
  rw [Equiv.swap_apply_left]

theorem turn_one (u : box.E) : (1 : Fin 2) ∈ (turn u).val ↔ (0 : Fin 2) ∈ u.val := by
  change Equiv.swap (0 : Fin 2) 1 1 ∈ u.val ↔ _
  rw [Equiv.swap_apply_right]

theorem turn_west : turn west = east := by
  apply Subtype.ext
  apply two_ext
  · exact (turn_zero west).trans (iff_of_false (by exact (show (1 : Fin 2) ≠ 0 by decide)) (by exact (show (0 : Fin 2) ≠ 1 by decide)))
  · exact (turn_one west).trans (iff_of_true rfl rfl)

theorem turn_east : turn east = west := by
  apply Subtype.ext
  apply two_ext
  · exact (turn_zero east).trans (iff_of_true rfl rfl)
  · exact (turn_one east).trans (iff_of_false (by exact (show (0 : Fin 2) ≠ 1 by decide)) (by exact (show (1 : Fin 2) ≠ 0 by decide)))

theorem acts_turn (M : CE.Obj box) (s : M.Iso M) (w : s.e (M.q west) = M.q east)
    (e : s.e (M.q east) = M.q west) (u : box.E) : s.e (M.q u) = M.q (turn u) := by
  rcases box_cases u with rfl|rfl|rfl|rfl
  · have t : turn ⊥ = ⊥ := Subtype.ext rfl
    rw [t,M.map_bot,s.bot]
  · rw [turn_west,w]
  · rw [turn_east,e]
  · have t : turn ⊤ = ⊤ := Subtype.ext rfl
    rw [t,M.map_top,s.top]

theorem box_match (hs : HasSwap G) (x y : CE.X box) {j : Fin 3} (h : SK (G.M box) j) :
    G.matchOn x y ↔ sData j (x.row 0) (x.row 1) = sData j (y.row 0) (y.row 1) := by
  cases h with
  | star h => exact iff_of_true (match_star h _ (G.id box)) rfl
  | meet ne l r =>
    simpa [sData] using match_bit ne (meet_read _ l r x) (meet_read _ l r y) _ (G.id box)
  | pair inj =>
    simp [sData,pair_eq_pair_iff]
    constructor
    · rintro ⟨s,_,e⟩
      rcases box_auto _ s with ⟨w,k⟩|⟨w,k⟩
      · left
        have fix (z : (G.M box).Q) : s.e z = z := by
          rcases box_values _ z with rfl|rfl|rfl|rfl
          · exact s.bot
          · exact w
          · exact k
          · exact s.top
        have col (r : CE.C) : y.col r = x.col r := inj ((congrFun e r).trans (fix _))
        have row (i : Fin 2) : x.row i = y.row i :=
          Set.ext fun r => by change i ∈ (x.col r).val ↔ i ∈ (y.col r).val; rw [col]
        exact ⟨row 0,row 1⟩
      · right
        have col (r : CE.C) : y.col r = turn (x.col r) :=
          inj ((congrFun e r).trans (acts_turn _ s w k _))
        constructor
        · ext r
          change (0 : Fin 2) ∈ (x.col r).val ↔ (1 : Fin 2) ∈ (y.col r).val
          rw [col,turn_one]
        · ext r
          change (1 : Fin 2) ∈ (x.col r).val ↔ (0 : Fin 2) ∈ (y.col r).val
          rw [col,turn_zero]
    · rintro (⟨h,k⟩|⟨h,k⟩)
      · refine ⟨_,G.id box,funext fun r => congrArg (G.M box).q (Subtype.ext ?_)⟩
        exact two_ext (Set.ext_iff.mp h.symm r) (Set.ext_iff.mp k.symm r)
      · obtain ⟨s,ha,w,e⟩ := hs
        refine ⟨s,ha,funext fun r => ?_⟩
        change (G.M box).q (y.col r) = s.e ((G.M box).q (x.col r))
        rw [acts_turn _ s w e]
        apply congrArg
        apply Subtype.ext
        apply two_ext
        · exact (Set.ext_iff.mp k.symm r).trans (turn_zero _).symm
        · exact (Set.ext_iff.mp h.symm r).trans (turn_one _).symm

end IU322
end
end

/-! ## Shape tests, realization and separation -/

section
/-! The fifteen actual keys. Their equalities are determined by the joint
shape, so their restrictions meet the mixed Borel test and retain exactly
the same equalities on each shape-preserving copy. -/

open Set Function
open scoped Classical
noncomputable section
namespace IU322

theorem key_swap (r : Rule) (p : P) : key r (flip p) = key r p := by
  simp only [key, flip_zero, flip_one]
  by_cases hab : (p 0).1 ⊆ (p 1).1
  · have hba : ¬ (p 1).1 ⊆ (p 0).1 :=
      fun h => (by decide : (0 : Fin 2) ≠ 1) (p.injective (Subtype.ext (hab.antisymm h)))
    rw [ite_eq_right hba, ite_eq_left hab, ite_eq_left hab]
  by_cases hba : (p 1).1 ⊆ (p 0).1
  · rw [ite_eq_left hba, ite_eq_right hab, ite_eq_left hba]
  rw [ite_eq_right hba, ite_eq_right hab, ite_eq_right hab, ite_eq_right hba]
  simp only [sData, inter_comm (p 1).1 (p 0).1, Set.pair_comm (p 1).1 (p 0).1]

section Shape
variable {α : Type} {s t : α → IU321.Xh}

/-- Equality of intersections is tested columnwise. Repeating an index
gives an individual row, so this also handles row versus intersection. -/
private theorem meet_test (s : α → IU321.Xh) (a b c d : α) :
    (s a).1 ∩ (s b).1 = (s c).1 ∩ (s d).1 ↔
      ∀ U ∈ IU321.shape s, (a ∈ U ∧ b ∈ U ↔ c ∈ U ∧ d ∈ U) := by
  constructor
  · intro h U hU
    rcases hU with rfl | ⟨D, rfl⟩
    · simp
    have col (r : CE.C) :
        (r ∈ (s a).1 ∧ r ∈ (s b).1 ↔ r ∈ (s c).1 ∧ r ∈ (s d).1) :=
      Set.ext_iff.mp h r
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨fun r hr => ((col r).mp ⟨ha r hr, hb r hr⟩).1,
        fun r hr => ((col r).mp ⟨ha r hr, hb r hr⟩).2⟩
    · rintro ⟨hc, hd⟩
      exact ⟨fun r hr => ((col r).mpr ⟨hc r hr, hd r hr⟩).1,
        fun r hr => ((col r).mpr ⟨hc r hr, hd r hr⟩).2⟩
  · exact fun h => Set.ext fun r => h (IU321.column s r) (IU321.column_mem s r)

private def readKey (r : Rule) (s : α → IU321.Xh) (a b : α) : Bool × Datum :=
  if (s a).1 ⊆ (s b).1 then (false, cData (cIndex r) (s a).1 (s b).1)
  else if (s b).1 ⊆ (s a).1 then (false, cData (cIndex r) (s b).1 (s a).1)
  else (separate r, sData (sIndex r) (s a).1 (s b).1)

private theorem readKey_transfer (r : Rule) (h : IU321.shape s = IU321.shape t)
    (a b c d : α) :
    readKey r s a b = readKey r s c d ↔ readKey r t a b = readKey r t c d := by
  have meet (i j k l : α) :
      (s i).1 ∩ (s j).1 = (s k).1 ∩ (s l).1 ↔
      (t i).1 ∩ (t j).1 = (t k).1 ∩ (t l).1 := by
    rw [meet_test, meet_test, h]
  have row (i j : α) : (s i).1 = (s j).1 ↔ (t i).1 = (t j).1 :=
    by simpa only [inter_self] using meet i i j j
  have cross (i j k : α) : (s i).1 = (s j).1 ∩ (s k).1 ↔
      (t i).1 = (t j).1 ∩ (t k).1 :=
    by simpa only [inter_self] using meet i i j k
  have inc (i j : α) : (s i).1 ⊆ (s j).1 ↔ (t i).1 ⊆ (t j).1 := by
    rw [← inter_eq_left, ← inter_eq_left]
    simpa only [inter_self] using meet i j i i
  have cc (i j k l : α) :
      cData (cIndex r) (s i).1 (s j).1 = cData (cIndex r) (s k).1 (s l).1 ↔
      cData (cIndex r) (t i).1 (t j).1 = cData (cIndex r) (t k).1 (t l).1 := by
    unfold cData
    split_ifs <;> simp [row]
  have ss (i j k l : α) :
      sData (sIndex r) (s i).1 (s j).1 = sData (sIndex r) (s k).1 (s l).1 ↔
      sData (sIndex r) (t i).1 (t j).1 = sData (sIndex r) (t k).1 (t l).1 := by
    unfold sData
    split_ifs <;> simp [Set.pair_eq_pair_iff, row, meet]
  have cs (i j k l : α) :
      cData (cIndex r) (s i).1 (s j).1 = sData (sIndex r) (s k).1 (s l).1 ↔
      cData (cIndex r) (t i).1 (t j).1 = sData (sIndex r) (t k).1 (t l).1 := by
    unfold cData sData
    split_ifs <;> simp [cross]
  have sc (i j k l : α) :
      sData (sIndex r) (s i).1 (s j).1 = cData (cIndex r) (s k).1 (s l).1 ↔
      sData (sIndex r) (t i).1 (t j).1 = cData (cIndex r) (t k).1 (t l).1 :=
    eq_comm.trans ((cs k l i j).trans eq_comm)
  simp only [readKey, inc]
  split_ifs <;> simp only [Prod.mk.injEq, cc, ss, cs, sc]

end Shape

abbrev arity : Unit → ℕ := fun _ => 2

def family (r : Rule) (_ : Unit) : P → Bool × Datum := key r

theorem key_byShape (r : Rule) : IU321.ByJointShape arity (family r) := by
  intro _ _ _ _ _ _ h
  exact readKey_transfer r h (.inl 0) (.inl 1) (.inr 0) (.inr 1)

def realize (r : Rule) : D → Bool × Datum := IU321.restrictRule arity (family r) ()

theorem realize_swap (r : Rule) (p : D) : realize r (flip p) = realize r p :=
  key_swap r (p.trans IU321.inclusion)

theorem realize_borel (r : Rule) : IU321.MixedBorel arity (fun _ => realize r) :=
  IU321.mixedBorel_restrictRule arity (family r) (key_byShape r)

theorem realize_same_copy (r : Rule) {e : IU321.Xh ↪ IU321.X} (he : IU321.PreservesShapes e)
    (p q : P) : realize r (p.trans e) = realize r (q.trans e) ↔ key r p = key r q :=
  IU321.restrictRule_same_copy arity (family r) (key_byShape r) he () () p q

section Separation

/-- A concrete pair of different countable sets defines a legal input,
including when one of those sets is empty. -/
private theorem makePair (a b : Set CE.C) (ha : a.Countable) (hb : b.Countable)
    (hne : a ≠ b) : ∃ p : P, (p 0).1 = a ∧ (p 1).1 = b := by
  let f (i : Fin 2) : IU321.Xh := if i = 0 then ⟨a,ha⟩ else ⟨b,hb⟩
  have h : f 0 ≠ f 1 := fun e => hne (congrArg Subtype.val e)
  have inj : Injective f := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact fun _ => rfl
    · exact fun e => (h e).elim
    · exact fun e => (h e.symm).elim
    · exact fun _ => rfl
  exact ⟨⟨f,inj⟩, rfl, rfl⟩

private theorem makeChain (a b : Set CE.C) (ha : a.Countable) (hb : b.Countable)
    (hne : a ≠ b) (hab : a ⊆ b) :
    ∃ p : P, ∀ r, key r p = (false, cData (cIndex r) a b) := by
  obtain ⟨p, h₀, h₁⟩ := makePair a b ha hb hne
  exact ⟨p, fun r => by simp only [key, h₀, h₁, ite_eq_left hab]⟩

private theorem makeFork (a b : Set CE.C) (ha : a.Countable) (hb : b.Countable)
    (hab : ¬ a ⊆ b) (hba : ¬ b ⊆ a) :
    ∃ p : P, ∀ r, key r p = (separate r, sData (sIndex r) a b) := by
  obtain ⟨p, h₀, h₁⟩ := makePair a b ha hb (fun h => hab h.subset)
  exact ⟨p, fun r => by simp only [key, h₀, h₁, ite_eq_right hab, ite_eq_right hba]⟩

private theorem indices_determine {r s : Rule} (hc : cIndex r = cIndex s)
    (hs : sIndex r = sIndex s) (he : separate r = false ↔ separate s = false) : r = s := by
  rcases r with i | i <;> rcases s with j | j
  · exact congrArg Sum.inl (Prod.ext hc hs)
  · exact (Bool.noConfusion (he.mpr rfl))
  · exact (Bool.noConfusion (he.mp rfl))
  · exact congrArg Sum.inr (Fin.castSucc_injective 3 hc)

/-- Two comparisons within each type recover its index. Two comparisons
across the types detect whether their answers can ever coincide. The
six inputs below use only subsets of a single three-point set. -/
theorem key_injective {r s : Rule}
    (h : ∀ p q, key r p = key r q ↔ key s p = key s q) : r = s := by
  let x : CE.C := fun _ => false
  let y : CE.C := fun _ => true
  let z : CE.C := fun n => decide (n = 0)
  have xy : x ≠ y := fun e => Bool.noConfusion (congrFun e 0)
  have xz : x ≠ z := fun e => Bool.noConfusion (congrFun e 0)
  have yz : y ≠ z := fun e => Bool.noConfusion (congrFun e 1)
  let A : Set CE.C := {x}
  let B : Set CE.C := {y}
  let C : Set CE.C := {z}
  let AB : Set CE.C := {x,y}
  let AC : Set CE.C := {x,z}
  have cA : A.Countable := countable_singleton _
  have cB : B.Countable := countable_singleton _
  have cC : C.Countable := countable_singleton _
  have cAB : AB.Countable := cB.insert x
  have cAC : AC.Countable := cC.insert x
  have ea : ∅ ≠ A := by simp [A]
  have eab : ∅ ≠ AB := (nonempty_of_mem (show x ∈ AB by simp [AB])).ne_empty.symm
  have aab : A ≠ AB := by
    intro e
    exact xy.symm (show y ∈ A from e.symm ▸ (show y ∈ AB by simp [AB]))
  have aac : A ≠ AC := by
    intro e
    exact xz.symm (show z ∈ A from e.symm ▸ (show z ∈ AC by simp [AC]))
  obtain ⟨p, hp⟩ := makeChain ∅ A countable_empty cA ea (empty_subset _)
  obtain ⟨q, hq⟩ := makeChain ∅ AB countable_empty cAB eab (empty_subset _)
  obtain ⟨t, ht⟩ := makeChain A AB cA cAB aab (by simp [A, AB])
  obtain ⟨u, hu⟩ := makeFork A B cA cB (by simp [A, B, xy]) (by simp [A, B, xy.symm])
  obtain ⟨v, hv⟩ := makeFork A C cA cC (by simp [A, C, xz]) (by simp [A, C, xz.symm])
  obtain ⟨w, hw⟩ := makeFork AB AC cAB cAC
    (not_subset.mpr ⟨y, by simp [AB], by simp [AC, xy.symm, yz]⟩)
    (not_subset.mpr ⟨z, by simp [AC], by simp [AB, xz.symm, yz.symm]⟩)
  have uv : ({A,B} : Set (Set CE.C)) ≠ {A,C} := by
    simp [Set.pair_eq_pair_iff, A, B, C, yz, xz]
  have uw : ({A,B} : Set (Set CE.C)) ≠ {AB,AC} := by
    simp [Set.pair_eq_pair_iff, aab, aac]
  have mu : A ∩ B = ∅ := by
    ext a
    simp [A, B]
    grind
  have mv : A ∩ C = ∅ := by
    ext a
    simp [A, C]
    grind
  have mw : AB ∩ AC = A := by
    ext a
    simp [AB, AC, A]
    grind
  have lo (i : Rule) : key i p = key i q ↔ cIndex i = 0 ∨ cIndex i = 1 := by
    rw [hp, hq]
    generalize cIndex i = j
    fin_cases j <;> simp [cData, aab]
  have hi (i : Rule) : key i q = key i t ↔ cIndex i = 0 ∨ cIndex i = 2 := by
    rw [hq, ht]
    generalize cIndex i = j
    fin_cases j <;> simp [cData, ea]
  have common (i : Rule) : key i u = key i v ↔ sIndex i = 0 ∨ sIndex i = 1 := by
    rw [hu, hv]
    generalize sIndex i = j
    fin_cases j <;> simp [sData, uv, mu, mv]
  have star (i : Rule) : key i u = key i w ↔ sIndex i = 0 := by
    rw [hu, hw]
    generalize sIndex i = j
    fin_cases j <;> simp [sData, uw, mu, mw, ea]
  have joint (i : Rule) : key i p = key i u ∨ key i p = key i w ↔ separate i = false := by
    rw [hp, hu, hw]
    rcases i with j | j
    · simp [separate]
    · fin_cases j <;> simp [separate, cIndex, sIndex, cData, sData, mu, mw]
  apply indices_determine
  · have hl := (lo r).symm.trans ((h p q).trans (lo s))
    have hh := (hi r).symm.trans ((h q t).trans (hi s))
    omega
  · have hc := (common r).symm.trans ((h u v).trans (common s))
    have hs := (star r).symm.trans ((h u w).trans (star s))
    omega
  · exact (joint r).symm.trans ((or_congr (h p u) (h p w)).trans (joint s))

theorem realize_injective {r s : Rule} {e : IU321.Xh ↪ IU321.X} (he : IU321.PreservesShapes e)
    (h : ∀ p q : P, realize r (p.trans e) = realize r (q.trans e) ↔
      realize s (p.trans e) = realize s (q.trans e)) : r = s :=
  key_injective fun p q => (realize_same_copy r he p q).symm.trans
    ((h p q).trans (realize_same_copy s he p q))

end Separation
end IU322
end
end

/-! ## Effect of the unary free-block decomposition -/

section
open Set Function IU321
namespace IU322

/-- Given a parametrization on which the injection has the unary block
formula, the composite preserves all finite shapes. Thus neither comparing
two restricted rules nor comparing a restricted rule to an original one
can identify different rules. -/
theorem thinning (t : X ↪ X) (e : Xh ↪ X) (he : PreservesShapes e)
    (b : Finset CE.C → Set CE.C) (hne : ∀ d, (b d).Nonempty)
    (hdisj : ∀ d d' r, r ∈ b d → r ∈ b d' → d = d')
    (hfree : ∀ (x : Xh) (r : CE.C), r ∈ (t (e x)).1 ↔
      ∃ d : Finset CE.C, (↑d : Set CE.C) ⊆ x.1 ∧ r ∈ b d) :
    PreservesShapes (e.trans t) ∧
    (∀ r s : Rule, (∀ p q : D, realize r (p.trans t) = realize r (q.trans t) ↔
      realize s (p.trans t) = realize s (q.trans t)) → r = s) ∧
    (∀ r s : Rule, (∀ p q : D, realize r (p.trans t) = realize r (q.trans t) ↔
      realize s p = realize s q) → r = s) := by
  classical
  have ht : PreservesShapes (e.trans t) := by
    intro m s
    let u : Fin m → Xh := forgetX ∘ (e.trans t) ∘ s
    change shape u = shape s
    have col (d : Finset CE.C) (r : CE.C) (hr : r ∈ b d) :
        column u r = block s d := by
      ext i
      change r ∈ (t (e (s i))).1 ↔ (↑d : Set CE.C) ⊆ (s i).1
      rw [hfree]
      constructor
      · rintro ⟨d', hsub, hr'⟩
        rwa [hdisj d d' r hr hr']
      · exact fun hsub => ⟨d, hsub, hr⟩
    have occurs (r : CE.C) : column u r ∈ shape s := by
      by_cases h : ∃ d, r ∈ b d
      · obtain ⟨d, hr⟩ := h
        exact Or.inr ⟨d, (col d r hr).symm⟩
      · have hempty : column u r = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun i hi => ?_
          obtain ⟨d, _, hr⟩ := (hfree (s i) r).mp hi
          exact h ⟨d, hr⟩
        rw [hempty]
        exact bottom_mem s
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ (rfl | ⟨d, rfl⟩)
      · exact bottom_mem _
      induction d using Finset.induction_on with
      | empty => simpa [block] using top_mem s
      | @insert r d _ ih =>
        have h : block u (insert r d) = column u r ∩ block u d := by
          ext i
          simp [block]
        rw [h]
        exact inter_mem (occurs r) ih
    · rintro _ (rfl | ⟨d, rfl⟩)
      · exact bottom_mem _
      obtain ⟨r, hr⟩ := hne d
      rw [← col d r hr]
      exact column_mem _ _
  refine ⟨ht, ?_, ?_⟩
  · intro r s h
    exact realize_injective ht fun p q => h (p.trans e) (q.trans e)
  · intro r s h
    exact key_injective fun p q => (realize_same_copy r ht p q).symm.trans
      ((h (p.trans e) (q.trans e)).trans (realize_same_copy s he p q))

end IU322
end

/-! ## Mixed comparison and swap -/

section
open Set Function
open scoped Classical
noncomputable section
namespace IU322

variable {G : CE.System Unit}

def Cross (G : CE.System Unit) :=
  ∃ s : (G.M line).Iso (G.M box), G.allow s

theorem layout (hs : HasSwap G) :
    ∃ r : Rule, CK (G.M line) (cIndex r) ∧ SK (G.M box) (sIndex r) ∧
      (Cross G ↔ separate r = false) := by
  by_cases h : Cross G
  · obtain ⟨s,ha⟩ := h
    obtain ⟨k,c,u⟩ := mixed_indices G hs s
    exact ⟨.inr k,c,u,iff_of_true ⟨s,ha⟩ rfl⟩
  · obtain ⟨i,c⟩ := line_quotients (G.M line)
    obtain ⟨j,u⟩ := box_quotients G hs
    exact ⟨.inl (i,j),c,u,iff_of_false h Bool.false_ne_true.symm⟩

theorem mixed_match (x : CE.X line) (y : CE.X box) (r : Rule)
    (c : CK (G.M line) (cIndex r)) (u : SK (G.M box) (sIndex r))
    (hc : Cross G ↔ separate r = false) :
    G.matchOn x y ↔
      (false,cData (cIndex r) (x.row 0) (x.row 1)) =
      (separate r,sData (sIndex r) (y.row 0) (y.row 1)) := by
  rcases r with ij|k
  · exact iff_of_false (fun ⟨s,h,_⟩ => Bool.false_ne_true.symm (hc.mp ⟨s,h⟩))
      (fun h => Bool.false_ne_true (congrArg Prod.fst h))
  · obtain ⟨s,a⟩ := hc.mpr rfl
    fin_cases k
    · change SK (G.M box) 0 at u
      cases u with
      | star h => exact iff_of_true (match_star h s a) rfl
    · change CK (G.M line) 1 at c
      change SK (G.M box) 1 at u
      cases c with
      | small _ m =>
        cases u with
        | meet ne l k =>
          change G.matchOn x y ↔ (false,cData 1 _ _) = (false,sData 1 _ _)
          simpa [cData,sData] using match_bit ne (small_read _ m x) (meet_read _ l k y) s a
    · change CK (G.M line) 2 at c
      change SK (G.M box) 1 at u
      cases c with
      | large _ m =>
        cases u with
        | meet ne l k =>
          change G.matchOn x y ↔ (false,cData 2 _ _) = (false,sData 1 _ _)
          simpa [cData,sData] using match_bit ne (large_read _ m x) (meet_read _ l k y) s a

theorem flip_inc {p : P} (h : Inc p) : Inc (flip p) := by
  simpa only [Inc,flip_zero,flip_one] using And.intro h.2 h.1

theorem fork_exists : ∃ p : P, Inc p := by
  let a : CE.C := fun _ => false
  let b : CE.C := fun _ => true
  have ne : a ≠ b := fun e => Bool.false_ne_true (congrFun e 0)
  let s (i : Fin 2) : IU321.Xh :=
    if i = 0 then ⟨{a},countable_singleton _⟩ else ⟨{b},countable_singleton _⟩
  have h : s 0 ≠ s 1 := fun e => ne (Set.singleton_injective (congrArg Subtype.val e))
  have inj : Injective s := by
    intro i j
    fin_cases i <;> fin_cases j
    · intro; rfl
    · exact fun k => (h k).elim
    · exact fun k => (h k.symm).elim
    · intro; rfl
  exact ⟨⟨s,inj⟩,fun k => ne (k (show a ∈ ({a} : Set CE.C) from rfl)),
    fun k => ne.symm (k (show b ∈ ({b} : Set CE.C) from rfl))⟩

theorem swap_of_match {p : P} (hp : Inc p)
    (h : G.matchOn (sx p hp) (sx (flip p) (flip_inc hp))) : HasSwap G := by
  obtain ⟨s,ha,he⟩ := h
  refine ⟨s,ha,?_,?_⟩
  · obtain ⟨r,hr⟩ := col_west hp.1
    have h₀ : (sx p hp).col r = west := Subtype.ext hr
    have h₁ : (sx (flip p) (flip_inc hp)).col r = east := by
      apply Subtype.ext
      change IU321.column (flip p) r = {1}
      apply two_ext
      · have n : r ∉ (p 1).1 := fun k => (show (1 : Fin 2) ≠ 0 by decide)
          (show (1 : Fin 2) ∈ ({0} : Set (Fin 2)) from hr ▸
            (show (1 : Fin 2) ∈ IU321.column p r from k))
        simp [IU321.column,n]
      · have m : r ∈ (p 0).1 := show (0 : Fin 2) ∈ IU321.column p r by rw [hr]; rfl
        simp [IU321.column,m]
    have z := congrFun he r
    simp only [comp_apply,h₀,h₁] at z
    exact z.symm
  · obtain ⟨r,hr⟩ := col_east hp.2
    have h₀ : (sx p hp).col r = east := Subtype.ext hr
    have h₁ : (sx (flip p) (flip_inc hp)).col r = west := by
      apply Subtype.ext
      change IU321.column (flip p) r = {0}
      apply two_ext
      · have m : r ∈ (p 1).1 := show (1 : Fin 2) ∈ IU321.column p r by rw [hr]; rfl
        simp [IU321.column,m]
      · have n : r ∉ (p 0).1 := fun k => (show (0 : Fin 2) ≠ 1 by decide)
          (show (0 : Fin 2) ∈ ({1} : Set (Fin 2)) from hr ▸
            (show (0 : Fin 2) ∈ IU321.column p r from k))
        simp [IU321.column,n]
    have z := congrFun he r
    simp only [comp_apply,h₀,h₁] at z
    exact z.symm

theorem line_key (r : Rule) (p : P) (h : Asc p) :
    key r p = (false,cData (cIndex r) (p 0).1 (p 1).1) := by
  simp only [key,ite_eq_left (show (p 0).1 ⊆ (p 1).1 from h)]

theorem box_key (r : Rule) (p : P) (h : Inc p) :
    key r p = (separate r,sData (sIndex r) (p 0).1 (p 1).1) := by
  simp only [key,ite_eq_right h.1,ite_eq_right h.2]

end IU322
end
end

/-! ## Same-copy classification for unordered pairs -/

section
open Set Function
open scoped Classical
noncomputable section
namespace IU322

variable {Y : Type*} (f : D → Y) (e : IU321.Xh ↪ IU321.X)

theorem values_c (p : P) (hp : Asc p) :
    CE.values (total f) e (cx p hp) = some (some (f (p.trans e))) := by
  change CE.evaluate (total f) e () p = _
  rw [CE.eval_exact,total_eval]

theorem values_s (p : P) (hp : Inc p) :
    CE.values (total f) e (sx p hp) = some (some (f (p.trans e))) := by
  change CE.evaluate (total f) e () p = _
  rw [CE.eval_exact,total_eval]

theorem orient (sym : ∀ p, f (flip p) = f p) (r : Rule) (p : P) :
    ∃ u : P, (Asc u ∨ Inc u) ∧ f (p.trans e) = f (u.trans e) ∧ key r p = key r u := by
  by_cases h : (p 0).1 ⊆ (p 1).1
  · exact ⟨p, .inl h,rfl,rfl⟩
  by_cases k : (p 1).1 ⊆ (p 0).1
  · exact ⟨flip p,.inl (by simpa only [Asc,flip_zero,flip_one] using k),
      (sym (p.trans e)).symm,(key_swap r p).symm⟩
  exact ⟨p,.inr ⟨h,k⟩,rfl,rfl⟩

/-- The original joint-shape test produces one CE system. Its restriction
to the two actual shapes forces exactly one key on this same embedding. -/
theorem classify_same_copy (sym : ∀ p, f (flip p) = f p)
    (h : IU321.MixedOn arity (fun _ => f) e) :
    ∃! r : Rule, ∀ p q : P, f (p.trans e) = f (q.trans e) ↔ key r p = key r q := by
  have hI : CE.Invariant (fun {_} x => CE.values (total f) e x) := CE.on_copy (bridge f e h)
  let G := hI.rule.system
  have swap : HasSwap G := by
    obtain ⟨p,hp⟩ := fork_exists
    apply swap_of_match hp
    apply (CE.Invariant.canonical hI _ _).mp
    rw [values_s,values_s]
    exact congrArg some (congrArg some (sym (p.trans e)).symm)
  obtain ⟨r,c,u,k⟩ := layout swap
  have cc (p q : P) (a : Asc p) (b : Asc q) :
      f (p.trans e) = f (q.trans e) ↔ key r p = key r q := by
    have z := CE.Invariant.canonical hI (cx p a) (cx q b)
    rw [values_c,values_c,Option.some.injEq,Option.some.injEq] at z
    simp only [line_key r p a,line_key r q b,Prod.mk.injEq,true_and]
    exact z.trans (line_match _ _ c)
  have ss (p q : P) (a : Inc p) (b : Inc q) :
      f (p.trans e) = f (q.trans e) ↔ key r p = key r q := by
    have z := CE.Invariant.canonical hI (sx p a) (sx q b)
    rw [values_s,values_s,Option.some.injEq,Option.some.injEq] at z
    simp only [box_key r p a,box_key r q b,Prod.mk.injEq,true_and]
    exact z.trans (box_match swap _ _ u)
  have cs (p q : P) (a : Asc p) (b : Inc q) :
      f (p.trans e) = f (q.trans e) ↔ key r p = key r q := by
    have z := CE.Invariant.canonical hI (cx p a) (sx q b)
    rw [values_c,values_s,Option.some.injEq,Option.some.injEq] at z
    rw [line_key r p a, box_key r q b]
    exact z.trans (mixed_match _ _ _ c u k)
  have result (p q : P) : f (p.trans e) = f (q.trans e) ↔ key r p = key r q := by
    obtain ⟨a,ha,ea,ka⟩ := orient f e sym r p
    obtain ⟨b,hb,eb,kb⟩ := orient f e sym r q
    rw [ea,eb,ka,kb]
    rcases ha with x|x <;> rcases hb with y|y
    · exact cc a b x y
    · exact cs a b x y
    · exact eq_comm.trans ((cs b a y x).trans eq_comm)
    · exact ss a b x y
  exact ⟨r,result,fun _ g => key_injective fun p q => (g p q).symm.trans (result p q)⟩

abbrev Pairs (α : Type) := {s : Set α // s.ncard = 2}

def pair {α : Type} (p : Fin 2 ↪ α) : Pairs α :=
  ⟨{p 0,p 1}, ncard_pair (p.injective.ne (by decide : (0 : Fin 2) ≠ 1))⟩

theorem pair_flip {α : Type} (p : Fin 2 ↪ α) : pair (flip p) = pair p := by
  apply Subtype.ext
  simp only [pair,flip_zero,flip_one,pair_comm (p 1) (p 0)]

theorem pair_surj {α : Type} : Surjective (pair (α := α)) := by
  rintro ⟨s,hs⟩
  obtain ⟨a,b,ne,rfl⟩ := ncard_eq_two.mp hs
  let t (i : Fin 2) := if i = 0 then a else b
  have ht : Injective t := by
    intro i j
    fin_cases i <;> fin_cases j
    · intro; rfl
    · exact fun h => (ne h).elim
    · exact fun h => (ne h.symm).elim
    · intro; rfl
  exact ⟨⟨t,ht⟩,rfl⟩

theorem pair_eq {α : Type} {p q : Fin 2 ↪ α} (h : pair p = pair q) :
    p = q ∨ p = flip q := by
  have z : ({p 0,p 1} : Set α) = {q 0,q 1} := congrArg Subtype.val h
  rcases pair_eq_pair_iff.mp z with ⟨l,k⟩|⟨l,k⟩
  · left
    apply Embedding.ext
    intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact l
    · exact k
  · right
    apply Embedding.ext
    intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [flip_zero,l]
    · rw [flip_one,k]

def unorderedKey (r : Rule) (a : Pairs IU321.Xh) : Bool × Datum :=
  key r (pair_surj a).choose

theorem unorderedKey_pair (r : Rule) (p : P) : unorderedKey r (pair p) = key r p := by
  unfold unorderedKey
  rcases pair_eq (pair_surj (pair p)).choose_spec with h|h
  · rw [h]
  · rw [h,key_swap]

def mapPair {α β : Type} (t : α ↪ β) (a : Pairs α) : Pairs β :=
  pair ((pair_surj a).choose.trans t)

theorem mapPair_pair {α β : Type} (t : α ↪ β) (p : Fin 2 ↪ α) :
    mapPair t (pair p) = pair (p.trans t) := by
  unfold mapPair
  rcases pair_eq (pair_surj (pair p)).choose_spec with h|h
  · rw [h]
  · rw [h]
    exact pair_flip (p.trans t)

theorem classify_unordered (F : Pairs IU321.X → Y)
    (mixed : IU321.MixedOn arity (fun _ p => F (pair p)) e) :
    ∃! r : Rule, ∀ a b : Pairs IU321.Xh,
      F (mapPair e a) = F (mapPair e b) ↔ unorderedKey r a = unorderedKey r b := by
  obtain ⟨r,hr,uniq⟩ := classify_same_copy (fun p => F (pair p)) e
    (fun p => congrArg F (pair_flip p)) mixed
  refine ⟨r,?_,?_⟩
  · intro a b
    obtain ⟨p,rfl⟩ := pair_surj a
    obtain ⟨q,rfl⟩ := pair_surj b
    rw [mapPair_pair,mapPair_pair,unorderedKey_pair,unorderedKey_pair]
    exact hr p q
  · intro s hs
    apply uniq
    intro p q
    simpa only [mapPair_pair,unorderedKey_pair] using hs (pair p) (pair q)

/-- ZFC, with exactly the public §3.1.1 ordinal obligation still explicit. -/
theorem fifteen_from_ordinalCopy (ord : IU321.OrdinalCopy.{0,0}) (F : Pairs IU321.X → Y)
    (hf : IU321.MixedBorel arity (fun _ p => F (pair p))) :
    ∃ e : IU321.Xh ↪ IU321.X, IU321.BorelLift e ∧ IU321.PreservesShapes e ∧
      ∃! r : Rule, ∀ a b : Pairs IU321.Xh,
        F (mapPair e a) = F (mapPair e b) ↔ unorderedKey r a = unorderedKey r b := by
  obtain ⟨t,hl,hp,h⟩ := IU321.common_mixed_from_ordinals arity (fun _ p => F (pair p)) ord hf
  exact ⟨t,hl,hp,classify_unordered t F h⟩

end IU322
end
end

/-! ## Realization on an explicit copy and the r23 intersection code -/

section
open Set Function
open scoped Classical IU321
noncomputable section
namespace IU322

/-- The copy used for realization only. Its Borel lift uses the same blank
convention as the mixed-equality theorem. -/
def padding : IU321.Xh ↪ IU321.X :=
  ⟨CE.Padding.copy,CE.Padding.injective⟩

theorem padding_shapes : IU321.PreservesShapes padding := by
  intro m s
  rw [← shape_bridge,← shape_bridge]
  exact CE.Padding.preserves (Fin m) s

theorem padding_lift : IU321.BorelLift padding := by
  apply IU321.borelLift_of_graph
  let tail : CE.C → CE.C := fun x n => x (n+1)
  have mt : Measurable tail := .of_eval fun i => measurable_pi_apply (i+1)
  have key (z : IU321.ENum × CE.C) :
      z.2 ∈ (padding (IU321.denote z.1)).1 ↔
        (∃ n, z.2 = CE.Padding.pad n) ∨
        (z.2 0 = false ∧ ∃ i, z.1 i = some (tail z.2)) := by
    constructor
    · rintro (⟨n,h⟩|⟨x,hx,h⟩)
      · exact .inl ⟨n,h.symm⟩
      · rw [← h]
        exact .inr ⟨rfl,hx⟩
    · rintro (⟨n,h⟩|⟨hz,h⟩)
      · exact .inl ⟨n,h.symm⟩
      · refine .inr ⟨tail z.2,h,?_⟩
        funext n
        cases n with
        | zero => exact hz.symm
        | succ i => rfl
  simp_rw [key]
  apply Measurable.setOf
  exact (Measurable.exists fun n => measurable_snd.eq_const (CE.Padding.pad n)).or
    ((((measurable_pi_apply 0).comp measurable_snd).eq_const false).and
      (.exists fun i => IU321.measurable_slot_eq ((measurable_pi_apply i).comp measurable_fst)
        (IU321.measurable_some.comp (mt.comp measurable_snd))))

def output (r : Rule) (a : Pairs IU321.X) : Bool × Datum :=
  unorderedKey r (mapPair IU321.inclusion a)

theorem output_pair (r : Rule) (p : D) : output r (pair p) = realize r p := by
  unfold output
  rw [mapPair_pair, unorderedKey_pair]
  rfl

theorem output_borel (r : Rule) :
    IU321.MixedBorel arity (fun _ p => output r (pair p)) := by
  simp_rw [output_pair]
  exact realize_borel r

theorem output_on_copy (r : Rule) {e : IU321.Xh ↪ IU321.X} (he : IU321.PreservesShapes e)
    (a b : Pairs IU321.Xh) :
    output r (mapPair e a) = output r (mapPair e b) ↔ unorderedKey r a = unorderedKey r b := by
  obtain ⟨p,rfl⟩ := pair_surj a
  obtain ⟨q,rfl⟩ := pair_surj b
  rw [mapPair_pair,mapPair_pair,output_pair,output_pair,unorderedKey_pair,unorderedKey_pair]
  exact realize_same_copy r he p q

theorem unique_on_copy (r : Rule) {e : IU321.Xh ↪ IU321.X} (he : IU321.PreservesShapes e) :
    ∃! s : Rule, ∀ a b : Pairs IU321.Xh,
      output r (mapPair e a) = output r (mapPair e b) ↔ unorderedKey s a = unorderedKey s b := by
  refine ⟨r,output_on_copy r he,fun s hs => ?_⟩
  apply key_injective
  intro p q
  have h := (hs (pair p) (pair q)).symm.trans (output_on_copy r he (pair p) (pair q))
  simpa only [unorderedKey_pair] using h

/-- All fifteen occur on one concrete Borel copy. Each realization has its
own indicated equality pattern on every shape-preserving copy. -/
theorem all_occur :
    Nat.card Rule = 15 ∧ IU321.BorelLift padding ∧ IU321.PreservesShapes padding ∧
    (∀ r, IU321.MixedBorel arity (fun _ p => output r (pair p))) ∧
    (∀ r (e : IU321.Xh ↪ IU321.X), IU321.PreservesShapes e →
      ∀ a b, output r (mapPair e a) = output r (mapPair e b) ↔
        unorderedKey r a = unorderedKey r b) ∧
    (∀ r s : Rule, (∀ a b : Pairs IU321.X, output r a = output r b ↔
      output s a = output s b) → r = s) := by
  refine ⟨fifteen,padding_lift,padding_shapes,output_borel,fun r _ he => output_on_copy r he,?_⟩
  intro r s h
  apply realize_injective padding_shapes
  intro p q
  simpa only [output_pair] using h (pair (p.trans padding)) (pair (q.trans padding))


/-- The final implication of the printed argument, on genuine unordered
pairs. The existence of this free-block parametrization is the separate
unary-list obligation of §3.1.1. -/
theorem no_collapse_of_blocks (t : IU321.X ↪ IU321.X) (e : IU321.Xh ↪ IU321.X)
    (he : IU321.PreservesShapes e) (b : Finset CE.C → Set CE.C)
    (hne : ∀ d, (b d).Nonempty)
    (hdisj : ∀ d d' r, r ∈ b d → r ∈ b d' → d = d')
    (hfree : ∀ (x : IU321.Xh) (r : CE.C), r ∈ (t (e x)).1 ↔
      ∃ d : Finset CE.C, (↑d : Set CE.C) ⊆ x.1 ∧ r ∈ b d) (r s : Rule) :
    ((∀ a c : Pairs IU321.X, output r (mapPair t a) = output r (mapPair t c) ↔
      output s (mapPair t a) = output s (mapPair t c)) → r = s) ∧
    ((∀ a c : Pairs IU321.X, output r (mapPair t a) = output r (mapPair t c) ↔
      output s a = output s c) → r = s) := by
  obtain ⟨_,h,k⟩ := thinning t e he b hne hdisj hfree
  constructor
  · intro eq
    apply h r s
    intro p q
    simpa only [mapPair_pair,output_pair] using eq (pair p) (pair q)
  · intro eq
    apply k r s
    intro p q
    simpa only [mapPair_pair,output_pair] using eq (pair p) (pair q)

end IU322
end
end

/-! ## Exact isomorphism and permission tests -/

section
open Function
open scoped Classical
noncomputable section
namespace IU322

private def endpoints {A B : CE.Shape Unit} (M : CE.Obj A) (N : CE.Obj B) (x : M.Q) : N.Q :=
  if x = ⊥ then ⊥ else ⊤

private theorem endpoint_bot {A B : CE.Shape Unit} (M : CE.Obj A) (N : CE.Obj B) :
    endpoints M N ⊥ = ⊥ := by simp [endpoints]

private theorem endpoint_top {A B : CE.Shape Unit} (M : CE.Obj A) (N : CE.Obj B)
    (h : (⊥ : M.Q) = ⊤ ↔ (⊥ : N.Q) = ⊤) :
    endpoints M N ⊤ = ⊤ := by
  unfold endpoints
  split
  · exact h.mp (by symm; assumption)
  · rfl

private theorem endpoint_iso (M : CE.Obj line) (N : CE.Obj box)
    (m : ∀ x : M.Q, x = ⊥ ∨ x = ⊤) (n : ∀ x : N.Q, x = ⊥ ∨ x = ⊤)
    (h : (⊥ : M.Q) = ⊤ ↔ (⊥ : N.Q) = ⊤) : Nonempty (M.Iso N) := by
  let e : M.Q ≃ N.Q := {
    toFun := endpoints M N
    invFun := endpoints N M
    left_inv := by
      intro x
      rcases m x with rfl|rfl
      · rw [endpoint_bot,endpoint_bot]
      · rw [endpoint_top _ _ h,endpoint_top _ _ h.symm]
    right_inv := by
      intro x
      rcases n x with rfl|rfl
      · rw [endpoint_bot,endpoint_bot]
      · rw [endpoint_top _ _ h.symm,endpoint_top _ _ h] }
  have eb : e ⊥ = ⊥ := endpoint_bot M N
  have et : e ⊤ = ⊤ := endpoint_top M N h
  refine ⟨e,?_,eb,et⟩
  intro x y
  rcases m x with rfl|rfl
  · rw [M.laws.2.2.2.1,eb,N.laws.2.2.2.1]
  · rw [M.laws.2.1,M.laws.2.2.2.2,et,N.laws.2.1,N.laws.2.2.2.2]

theorem overlap (G : CE.System Unit) (hs : HasSwap G) :
    Nonempty ((G.M line).Iso (G.M box)) ↔
      ∃ i : Fin 3, CK (G.M line) i.castSucc ∧ SK (G.M box) (if i = 0 then 0 else 1) := by
  refine ⟨fun ⟨s⟩ => mixed_indices G hs s,?_⟩
  rintro ⟨i,c,u⟩
  let M := G.M line
  let N := G.M box
  have binary (hm : M.q mid = ⊥ ∨ M.q mid = ⊤)
      (hn : N.q west = ⊥) (hk : N.q east = ⊥) (h : (⊥ : M.Q) = ⊤ ↔ (⊥ : N.Q) = ⊤) :
      Nonempty (M.Iso N) := by
    apply endpoint_iso M N _ _ h
    · intro x
      rcases line_values M x with rfl|rfl|rfl
      · exact .inl rfl
      · exact hm
      · exact .inr rfl
    · intro x
      rcases box_values N x with rfl|rfl|rfl|rfl
      · exact .inl rfl
      · exact .inl hn
      · exact .inl hk
      · exact .inr rfl
  fin_cases i
  · change CK M 0 at c
    change SK N 0 at u
    cases c with
    | star a =>
      cases u with
      | star b =>
        exact binary (.inl (trivial_q M a _)) (trivial_q N b _) (trivial_q N b _) (iff_of_true a b)
  · change CK M 1 at c
    change SK N 1 at u
    cases c with
    | small a h =>
      cases u with
      | meet b l r => exact binary (.inl h) l r (iff_of_false a b)
  · change CK M 2 at c
    change SK N 1 at u
    cases c with
    | large a h =>
      cases u with
      | meet b l r => exact binary (.inr h) l r (iff_of_false a b)

theorem permissions (G : CE.System Unit) (hs : HasSwap G) :
    (∀ s : (G.M line).Iso (G.M line), s = CE.Obj.Iso.id _ ∧ G.allow s) ∧
    (∀ s : (G.M box).Iso (G.M box), G.allow s) ∧
    (∀ s t : (G.M line).Iso (G.M box), s = t) ∧
    (∀ s : (G.M line).Iso (G.M box), G.allow s ↔ Cross G) ∧
    (∀ s : (G.M box).Iso (G.M line), G.allow s ↔ Cross G) := by
  refine ⟨?_,?_,mixed_unique G hs,?_,?_⟩
  · intro s
    have h : s = CE.Obj.Iso.id _ := CE.Obj.Iso.ext (line_rigid _ s)
    exact ⟨h,h.symm ▸ G.id line⟩
  · intro s
    rcases box_auto _ s with ⟨w,e⟩|⟨w,e⟩
    · have h : s = CE.Obj.Iso.id _ := by
        apply CE.Obj.Iso.ext
        intro z
        change s.e z = z
        rcases box_values _ z with rfl|rfl|rfl|rfl
        · exact s.bot
        · exact w
        · exact e
        · exact s.top
      rw [h]
      exact G.id box
    · obtain ⟨t,a,k,l⟩ := hs
      have h : s = t := by
        apply CE.Obj.Iso.ext
        intro z
        rcases box_values _ z with rfl|rfl|rfl|rfl
        · exact s.bot.trans t.bot.symm
        · exact w.trans k.symm
        · exact e.trans l.symm
        · exact s.top.trans t.top.symm
      rwa [h]
  · intro s
    exact ⟨fun a => ⟨s,a⟩, fun ⟨t,a⟩ => (mixed_unique G hs t s) ▸ a⟩
  · intro s
    refine ⟨fun a => ⟨s.inv,G.inv a⟩,?_⟩
    rintro ⟨t,a⟩
    have b : G.allow s.inv := (mixed_unique G hs t s.inv) ▸ a
    exact G.inv b

end IU322
end
end
