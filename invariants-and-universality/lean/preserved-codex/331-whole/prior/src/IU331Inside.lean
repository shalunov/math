module

public import IU331HCReader

/-!
# Internal HC colors and first-layer list, §3.3.1

Work in a transitive set closed under the displayed elementary operations.
All output graphs are sets in that same parameter. No choice of enumerations
indexed by all roots is required in the model.
-/

@[expose] public section
noncomputable section
namespace InvariantsUniversality.Inside
open InvariantsUniversality.Layer InvariantsUniversality.Palette
open Set
open ZFSet (pair)

variable {M : V}

/-- The exact set of values of a presentation belongs to M. -/
def Has {A : Type*} (M : V) (c : A → V) : Prop :=
  ∃ s ∈ M, ∀ v : V, v ∈ s ↔ ∃ a, c a = v

def Graph {A : Type*} (M : V) (c f : A → V) :=
  Has M (fun a => pair (c a) (f a))

abbrev El (s : V) := {x : V // x ∈ s}
def times {A B : Type*} (c : A → V) (d : B → V) (p : A × B) := pair (c p.1) (d p.2)

variable {A B : Type 1} {c : A → V} {d : B → V} {f g : A → V} {p q : A → Prop}

/- Finite first-order expressions on coded inputs. The only infinitary
indexing in a term is bounded collection over an actual member of M.
The quantifier in a formula ranges over M itself or a member of M. -/
mutual
inductive E (M : V) : {A : Type 1} → (A → V) → (A → V) → Prop where
  | arg {A : Type 1} (c : A → V) : E M c c
  | const {A : Type 1} {c : A → V} {v : V} (h : v ∈ M) : E M c (fun _ => v)
  | mk {A : Type 1} {c f g : A → V} (u : E M c f) (v : E M c g) : E M c (fun a => pair (f a) (g a))
  | fst {A : Type 1} {c f g : A → V} (u : E M c (fun a => pair (f a) (g a))) : E M c f
  | snd {A : Type 1} {c f g : A → V} (u : E M c (fun a => pair (f a) (g a))) : E M c g
  | app {A : Type 1} {c f g : A → V} {s : V} (u : E M c f) (hs : s ∈ M)
      (e : ∀ a y, pair (f a) y ∈ s ↔ y = g a) : E M c g
  | sub {A : Type 1} {B : Type 1} {c f : A → V} {d : B → V} {i : B → A} (u : E M c f) (v : E M d (c ∘ i)) : E M d (f ∘ i)
  | collect {A : Type 1} {B : Type 1} {c f : A → V} {b : B → V} {h : A × B → V} {r : A × B → Prop}
      (hb : Has M b) (u : E M (times c b) h) (v : D M (times c b) r)
      (e : ∀ a z, z ∈ f a ↔ ∃ j, r (a,j) ∧ h (a,j) = z) : E M c f

inductive D (M : V) : {A : Type 1} → (A → V) → (A → Prop) → Prop where
  | eq {A : Type 1} {c f g : A → V} (u : E M c f) (v : E M c g) : D M c (fun a => f a = g a)
  | mem {A : Type 1} {c f g : A → V} (u : E M c f) (v : E M c g) : D M c (fun a => f a ∈ g a)
  | neg {A : Type 1} {c : A → V} {p : A → Prop} (u : D M c p) : D M c (fun a => ¬ p a)
  | and {A : Type 1} {c : A → V} {p q : A → Prop} (u : D M c p) (v : D M c q) : D M c (fun a => p a ∧ q a)
  | all {A : Type 1} {B : Type 1} {c : A → V} {b : B → V} {r : A → B → Prop}
      (hb : Has M b ∨ (∀ v : V, v ∈ M ↔ ∃ j, b j = v))
      (u : D M (times c b) (fun a => r a.1 a.2)) : D M c (fun a => ∀ j, r a j)
end

/-- Elementary closure requirements, independent of hosts or colors.
Separation and image concern only the finite syntax above. -/
structure Closed (M : V) : Prop where
  down : ∀ {x y : V}, x ∈ y → y ∈ M → x ∈ M
  zero : (∅ : V) ∈ M
  insert : ∀ {x y : V}, x ∈ M → y ∈ M → insert x y ∈ M
  prod : ∀ {x y : V}, x ∈ M → y ∈ M → ZFSet.prod x y ∈ M
  hull : ∀ x ∈ M, ∃ t ∈ M, x ⊆ t ∧ ∀ {a b : V}, a ∈ t → b ∈ a → b ∈ t
  image : ∀ {I : Type 1} {e u : I → V}, Has M e → E M e u → Has M u
  sep : ∀ {I : Type 1} {e : I → V} {r : I → Prop}, Has M e → D M e r →
    ∃ s ∈ M, ∀ v : V, v ∈ s ↔ ∃ i, r i ∧ e i = v

theorem elHas {s : V} (hs : s ∈ M) : Has M (@Subtype.val V (· ∈ s)) :=
  ⟨s, hs, fun _ => ⟨fun h => ⟨⟨_, h⟩, rfl⟩, by rintro ⟨i,rfl⟩; exact i.property⟩⟩

theorem Has.prod (Z : Closed M) (hc : Has M c) (hd : Has M d) : Has M (times c d) := by
  obtain ⟨x,hx,e⟩ := hc
  obtain ⟨y,hy,k⟩ := hd
  refine ⟨_, Z.prod hx hy, fun z => ?_⟩
  rw [ZFSet.mem_prod]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    obtain ⟨i,rfl⟩ := (e _).mp ha
    obtain ⟨j,rfl⟩ := (k _).mp hb
    exact ⟨(i,j),rfl⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_, (e _).mpr ⟨i,rfl⟩, _, (k _).mpr ⟨j,rfl⟩, rfl⟩

theorem E.left (c : A → V) (d : B → V) : E M (times c d) (fun a => c a.1) :=
  E.fst (g := fun a => d a.2) (.arg _)

theorem E.right (c : A → V) (d : B → V) : E M (times c d) (fun a => d a.2) :=
  E.snd (f := fun a => c a.1) (.arg _)

theorem E.lift (u : E M c f) (d : B → V) : E M (times c d) (fun a => f a.1) :=
  u.sub (i := Prod.fst) (.left _ _)

theorem D.congr (h : D M c p) (e : ∀ x, p x ↔ q x) : D M c q := (funext fun i => propext (e i)) ▸ h

theorem D.or (h : D M c p) (k : D M c q) : D M c (fun a => p a ∨ q a) :=
  (h.neg.and k.neg).neg.congr fun _ => by tauto

theorem D.imp (h : D M c p) (k : D M c q) : D M c (fun a => p a → q a) :=
  (h.neg.or k).congr fun _ => by tauto

theorem D.iff (h : D M c p) (k : D M c q) : D M c (fun a => p a ↔ q a) :=
  ((h.imp k).and (k.imp h)).congr fun _ => by tauto

theorem D.ex {r : A → B → Prop} (hd : Has M d)
    (u : D M (times c d) (fun a => r a.1 a.2)) : D M c (fun a => ∃ j, r a j) :=
  (D.all (r := fun a j => ¬ r a j) (.inl hd) u.neg).neg.congr fun _ => by simp

theorem D.triv (c : A → V) : D M c (fun _ => True) :=
  (D.eq (.arg c) (.arg c)).congr fun _ => iff_true_intro rfl

theorem Has.mem (Z : Closed M) (hc : Has M c) (i) : c i ∈ M := by
  obtain ⟨s,hs,h⟩ := hc
  exact Z.down ((h _).mpr ⟨i,rfl⟩) hs

theorem E.graph (Z : Closed M) (hc : Has M c) (u : E M c f) : Graph M c f :=
  Z.image hc ((E.arg c).mk u)

theorem E.ofGraph (h : Graph M c f) (hc : Function.Injective c) : E M c f := by
  obtain ⟨s,hs,he⟩ := h
  refine (E.arg c).app hs fun i y => ?_
  rw [he]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨u,v⟩ := ZFSet.pair_injective hj
    exact v.symm.trans (congrArg f (hc u))
  · rintro rfl
    exact ⟨i,rfl⟩

theorem sep_exact (Z : Closed M) (hc : Has M c) (hi : Function.Injective c) (hp : D M c p) :
    ∃ s ∈ M, (∀ i, c i ∈ s ↔ p i) ∧ (∀ v ∈ s, ∃ i, c i = v) := by
  obtain ⟨s,hs,k⟩ := Z.sep hc hp
  refine ⟨s,hs, fun i => ?_, fun v h => ?_⟩
  · rw [k]
    exact ⟨fun ⟨j,h,e⟩ => hi e ▸ h, fun h => ⟨i,h,rfl⟩⟩
  · obtain ⟨i,_,e⟩ := (k _).mp h
    exact ⟨i,e⟩

/-- Internal least fixed point of a definable positive operator, on a set.
The intersection only quantifies over pre-fixed points belonging to M. -/
theorem fixed (Z : Closed M) (hd : Has M d) (hi : Function.Injective d)
    (P : V → B → Prop) (mono : ∀ {s t : V}, s ⊆ t → ∀ i, P s i → P t i)
    (form : ∀ {I : Type 1} {b g : I → V} (u : I → B),
      E M b g → E M b (d ∘ u) → D M b (fun i => P (g i) (u i))) :
    ∃ s ∈ M, ∀ i, d i ∈ s ↔ P s i := by
  let good (t : V) := ∀ i, P t i → d i ∈ t
  let allM (i : B) := ∀ t : El M, good t.val → d i ∈ t.val
  have h : D M d allM := by
    let b : El M → V := Subtype.val
    refine D.all (b := b) (.inr fun v => ⟨fun hv => ⟨⟨v,hv⟩,rfl⟩, ?_⟩) ?_
    · rintro ⟨t,rfl⟩
      exact t.property
    have l := E.left (M := M) d b
    have r := E.right (M := M) d b
    refine D.imp (D.all (b := d) (.inl hd) ?_) (.mem l r)
    exact D.imp (form Prod.snd (r.lift d) (E.right _ d)) (.mem (E.right _ d) (r.lift d))
  obtain ⟨s,hs,k,rangeS⟩ := sep_exact Z hd hi h
  have least {t : V} (ht : t ∈ M) (u : good t) : s ⊆ t := by
    intro v hv
    obtain ⟨i,rfl⟩ := rangeS v hv
    exact (k i).mp hv ⟨t,ht⟩ u
  have gs : good s := fun i e => (k i).mpr fun t gt => gt i (mono (least t.property gt) i e)
  obtain ⟨t,ht,kt,ran⟩ := sep_exact Z hd hi (form id (.const hs) (.arg d))
  have sub : t ⊆ s := by
    intro v hv
    obtain ⟨i,rfl⟩ := ran v hv
    exact gs i ((kt i).mp hv)
  have gt : good t := fun i e => (kt i).mpr (mono sub i e)
  exact ⟨s, hs, fun i => ⟨fun e => (kt i).mp (least ht gt e), gs i⟩⟩


section
variable {t : V}

def downSet (t : V) := ∀ {a b : V}, a ∈ t → b ∈ a → b ∈ t
abbrev val (t : V) : El t → V := Subtype.val
def rect (t : V) := times (val t) (val t)

def step (reach : Bool) (s : V) (p : El t × El t) : Prop :=
  if reach then p.1.val = p.2.val ∨
    ∃ u : El t, u.val ∈ p.1.val ∧ pair u.val p.2.val ∈ s
  else ∃ u : El t, u.val ∈ p.1.val ∧
    ∀ v : El t, v.val ∈ p.2.val → pair u.val v.val ∈ s

theorem step_def (ht : t ∈ M) (reach : Bool) (k : A → El t × El t)
    (hs : E M c f) (h : E M c (rect t ∘ k)) : D M c (fun i => step reach (f i) (k i)) := by
  have a : E M c (fun i => (k i).1.val) := .fst (g := fun i => (k i).2.val) h
  have b : E M c (fun i => (k i).2.val) := .snd (f := fun i => (k i).1.val) h
  have u := E.right (M := M) c (val t)
  have l := D.mem u (a.lift _)
  have v := E.right (M := M) (times c (val t)) (val t)
  cases reach
  · exact D.ex (elHas ht) (l.and (D.all (.inl (elHas ht))
      ((D.mem v ((b.lift _).lift _)).imp
        (.mem ((u.lift _).mk v) ((hs.lift _).lift _)))))
  · exact (D.eq a b).or (D.ex (elHas ht) (l.and (.mem (u.mk (b.lift _)) (hs.lift _))))

/-- Exact, uniform reachability (true) and strict rank comparison (false).
Both recurse on the first set by membership. -/
theorem table (Z : Closed M) (ht : t ∈ M) (down : downSet t) (reach : Bool) :
    ∃ s ∈ M, ∀ x y : El t, pair x.val y.val ∈ s ↔
      if reach then y.val ∈ tc x.val else y.val.rank < x.val.rank := by
  have inj : Function.Injective (rect t) := by
    intro x y h
    obtain ⟨e,u⟩ := ZFSet.pair_injective h
    exact Prod.ext (Subtype.ext e) (Subtype.ext u)
  have mono : ∀ {s w : V}, s ⊆ w → ∀ i : El t × El t, step reach s i → step reach w i := by
    intro s w sub i
    cases reach
    · exact fun ⟨u,e,k⟩ => ⟨u,e,fun v h => sub (k v h)⟩
    · exact Or.imp_right fun ⟨u,e,k⟩ => ⟨u,e,sub k⟩
  obtain ⟨s,hs,e⟩ := fixed Z (Has.prod Z (elHas ht) (elHas ht)) inj
    (step reach) mono (step_def ht reach)
  refine ⟨s,hs,?_⟩
  rintro ⟨x,hx⟩
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro y
    refine (e (⟨x,hx⟩,y)).trans ?_
    cases reach
    · constructor
      · rintro ⟨u,hu,k⟩
        refine ZFSet.lt_rank_iff.mpr ⟨u.val, hu, ZFSet.rank_le_iff.mpr ?_⟩
        intro v hv
        exact (ih u.val hu u.property ⟨v,down y.property hv⟩).mp (k _ hv)
      · intro hl
        obtain ⟨u,hu,le⟩ := ZFSet.lt_rank_iff.mp hl
        exact ⟨⟨u,down hx hu⟩, hu, fun v hv =>
          (ih u hu (down hx hu) v).mpr (ZFSet.rank_le_iff.mp le hv)⟩
    · constructor
      · rintro (he | ⟨u,hu,k⟩)
        · change x = y.val at he
          change y.val ∈ tc x
          rw [he]
          exact .refl
        · exact Relation.ReflTransGen.head hu ((ih _ hu u.property y).mp k)
      · intro hy
        change y.val ∈ tc x at hy
        rcases Relation.ReflTransGen.cases_head hy with e' | ⟨u,hu,k⟩
        · exact Or.inl e'
        · exact Or.inr ⟨⟨u,down hx hu⟩,hu,(ih u hu (down hx hu) y).mpr k⟩

end


theorem D.const (c : A → V) (P : Prop) : D M c (fun _ => P) := by
  by_cases h : P
  · exact (D.triv c).congr fun _ => iff_of_true trivial h
  · exact (D.triv c).neg.congr fun _ => iff_of_false (not_not.mpr trivial) h

theorem D.fin {I : Type*} [Finite I] {r : A → I → Prop}
    (h : ∀ i, D M c (fun a => r a i)) : D M c (fun a => ∀ i, r a i) := by
  suffices ∀ S : Set I, S.Finite → D M c (fun a => ∀ i ∈ S, r a i) from
    (this univ (finite_univ)).congr fun _ => by simp
  intro S hs
  induction S, hs using Set.Finite.induction_on with
  | empty => exact (D.triv _).congr fun _ => by simp
  | @insert i _ _ _ ih => exact ((h i).and ih).congr fun _ => by simp

theorem D.eqSets {I : Type*} [Finite I] {u v : A → Set I}
    (h : ∀ i, D M c (fun a => i ∈ u a)) (k : ∀ i, D M c (fun a => i ∈ v a)) :
    D M c (fun a => u a = v a) := by
  simp only [Set.ext_iff]
  exact D.fin fun i => (h i).iff (k i)

section
variable {t : V}

structure Tables (M t : V) : Prop where
  ht : t ∈ M
  down : downSet t
  reach : ∃ s ∈ M, ∀ x y : El t, pair x.val y.val ∈ s ↔ y.val ∈ tc x.val
  lt : ∃ s ∈ M, ∀ x y : El t, pair x.val y.val ∈ s ↔ y.val.rank < x.val.rank

theorem tables (Z : Closed M) (h : Has M c) :
    ∃ t, Tables M t ∧ ∀ i, c i ∈ t := by
  obtain ⟨s,hs,e⟩ := h
  obtain ⟨t,ht,sub,u⟩ := Z.hull s hs
  exact ⟨t, ⟨ht,u,table Z ht u true,table Z ht u false⟩, fun i => sub ((e _).mpr ⟨i,rfl⟩)⟩

theorem Tables.contains (T : Tables M t) {a b : V} (ha : a ∈ t) (h : b ∈ tc a) : b ∈ t := by
  change Relation.ReflTransGen _ _ _ at h
  induction h with
  | refl => exact ha
  | tail _ h ih => exact T.down ih h

theorem Tables.less (T : Tables M t) (u : E M c f) (v : E M c g)
    (hf : ∀ a, f a ∈ t) (hg : ∀ a, g a ∈ t) :
    D M c (fun i => (f i).rank < (g i).rank) := by
  obtain ⟨s,hs,e⟩ := T.lt
  exact (D.mem (v.mk u) (.const hs)).congr fun i => e ⟨_,hg i⟩ ⟨_,hf i⟩

def band (t y : V) (ξ : Ordinal.{0}) : V := t.sep (fun x => x ∈ layer y ξ)

theorem Tables.bandEq (T : Tables M t) {x : V} (h : x ∈ t) (ξ : Ordinal.{0}) :
    (band t x ξ : Set V) = layer x ξ := by
  ext u
  exact ZFSet.mem_sep.trans (and_iff_right_of_imp fun e => T.contains h e.1)

theorem Tables.atRank (T : Tables M t) (u : E M c f) (v : E M c g)
    (hf : ∀ a, f a ∈ t) (hg : ∀ a, g a ∈ t) :
    E M c (fun i => band t (f i) (g i).rank) := by
  obtain ⟨s,hs,e⟩ := T.reach
  have y := u.lift (val t)
  have x := E.right (M := M) c (val t)
  have z := v.lift (val t)
  have r := (D.mem (y.mk x) (.const hs)).congr
    (q := fun a => a.2.val ∈ tc (f a.1)) fun a => e ⟨_,hf a.1⟩ a.2
  have l := T.less x z (fun a => a.2.property) (fun a => hg a.1)
  have m := T.less z x (fun a => hg a.1) (fun a => a.2.property)
  have k := (l.neg.and m.neg).congr (q := fun a => a.2.val.rank = (g a.1).rank)
    fun _ => ⟨fun h => le_antisymm (le_of_not_gt h.2) (le_of_not_gt h.1),
      fun h => ⟨h.not_lt,h.symm.not_lt⟩⟩
  refine E.collect (elHas T.ht) x (r.and k) fun i a => ?_
  rw [band, ZFSet.mem_sep]
  exact ⟨fun h => ⟨⟨a,h.1⟩, h.2, rfl⟩, by rintro ⟨j,h,rfl⟩; exact ⟨j.property,h⟩⟩

variable {n : ℕ} {y : A → Fin n → V} {w : A → V}

theorem Tables.eqTest (T : Tables M t) (u : ∀ i, E M c (fun a => y a i))
    (v : E M c w) (hy : ∀ a i, y a i ∈ t) (hw : ∀ a, w a ∈ t) (i j : Fin n) :
    D M c (fun a => slice (y a) (w a).rank i = slice (y a) (w a).rank j) := by
  have b (k) := T.atRank (u k) v (fun a => hy a k) hw
  apply (D.eq (b i) (b j)).congr
  intro a
  rw [← SetLike.coe_set_eq, T.bandEq (hy a i), T.bandEq (hy a j)]
  rfl

theorem Tables.shapeTest (T : Tables M t) (u : ∀ i, E M c (fun a => y a i))
    (v : E M c w) (hy : ∀ a i, y a i ∈ t) (hw : ∀ a, w a ∈ t) (s : Set (Fin n)) :
    D M c (fun a => s ∈ closedShape (slice (y a) (w a).rank)) := by
  by_cases hs : s = ∅
  · exact (D.triv c).congr fun _ => iff_of_true trivial (Or.inl hs)
  simp only [mem_closedShape_iff _ hs]
  refine D.fin fun i => D.imp (D.fin fun p => D.imp ?_ (.const _ _)) (.const _ _)
  have b (j) := T.atRank (u j) v (fun a => hy a j) hw
  let r (a : A) (x : El t) := column (slice (y a) (w a).rank) x.val = p.val
  have e : D M c (fun a => ∃ x : El t, r a x) := by
    refine D.ex (elHas T.ht) (D.eqSets (fun j => ?_) (fun _ => .const _ _))
    apply (D.mem (E.right _ (val t)) ((b j).lift _)).congr
    intro a
    exact (Set.ext_iff.mp (T.bandEq (hy a.1 j) (w a.1).rank) a.2.val)
  apply e.congr
  intro a
  constructor
  · exact fun ⟨x,h⟩ => ⟨x.val,h⟩
  · rintro ⟨x,hx⟩
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hs
    have h : x ∈ layer (y a j) (w a).rank :=
      show j ∈ column (slice (y a) (w a).rank) x from hx.symm ▸ p.property hj
    exact ⟨⟨x,T.contains (hy a j) h.1⟩,hx⟩


def same (x : Fin n → V) (ξ : Ordinal.{0}) := ∀ i j, slice x ξ i = slice x ξ j

theorem Tables.diff (T : Tables M t) {x : Fin n → V} (h : ∀ i, x i ∈ t)
    {ξ : Ordinal.{0}} (hd : ¬ same x ξ) : ∃ a : El t, a.val.rank = ξ := by
  by_contra he
  have empty (i) : slice x ξ i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro b hb
    exact he ⟨⟨b,T.contains (h i) hb.1⟩,hb.2⟩
  exact hd fun i j => (empty i).trans (empty j).symm

theorem Tables.read_iff (T : Tables M t) {x : Fin n → V} (h : ∀ i, x i ∈ t)
    (s : Set (Fin n)) :
    s ∈ (readout t.rank x).val ↔
    ∀ a : El t, ¬ same x a.val.rank →
      (∀ b : El t, b.val.rank < a.val.rank → same x b.val.rank) →
      Function.Injective (slice x a.val.rank) → s ∈ closedShape (slice x a.val.rank) := by
  rw [mem_readout_iff]
  constructor
  · intro k a hd hl hi
    refine k ⟨_, ZFSet.rank_lt_of_mem a.property⟩ hd ?_ hi
    intro η hη
    by_contra hn
    obtain ⟨b,hb⟩ := T.diff h hn
    exact hn (hb ▸ hl b (hb.symm ▸ (show η.val < a.val.rank from hη)))
  · intro k ξ hd hl hi
    obtain ⟨a,ha⟩ := T.diff h hd
    have ha' : ξ = ⟨a.val.rank, ZFSet.rank_lt_of_mem a.property⟩ := Subtype.ext ha.symm
    subst ξ
    exact k a hd (fun b hlt => hl ⟨_, ZFSet.rank_lt_of_mem b.property⟩ hlt) hi

theorem Tables.readTest (T : Tables M t) (u : ∀ i, E M c (fun a => y a i))
    (hy : ∀ a i, y a i ∈ t) (s : Set (Fin n)) :
    D M c (fun a => s ∈ (readout t.rank (y a)).val) := by
  have k := E.right (M := M) c (val t)
  have l (i) := (u i).lift (val t)
  have h (a : A × El t) := hy a.1
  have e := T.eqTest l k h (fun a => a.2.property)
  have m := T.shapeTest l k h (fun a => a.2.property) s
  have v := E.right (M := M) (times c (val t)) (val t)
  have lt := T.less v (k.lift _) (fun a => a.2.property) (fun a => a.1.2.property)
  have b := T.eqTest (fun i => (l i).lift _) v (fun a => h a.1) (fun a => a.2.property)
  apply D.congr (e := fun a => (T.read_iff (hy a) s).symm)
  refine D.all (.inl (elHas T.ht)) (D.imp (D.neg (D.fin fun i => D.fin (e i))) ?_)
  refine D.imp (D.all (.inl (elHas T.ht)) (lt.imp (D.fin fun i => D.fin (b i)))) ?_
  change D M _ (fun a : A × El t =>
    (∀ i j, slice (y a.1) a.2.val.rank i = slice (y a.1) a.2.val.rank j → i = j) →
      s ∈ closedShape (slice (y a.1) a.2.val.rank))
  exact (D.fin fun i => D.fin fun j => (e i j).imp (.const _ _)).imp m

end


/-- Canonical finite set codes use von Neumann naturals. -/
def num : ℕ → V
  | 0 => ∅
  | n+1 => insert (num n) (num n)

theorem num_inj : Function.Injective num := by
  have lt (i j : ℕ) (l : i < j) : num i ∈ num j := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [num,ZFSet.mem_insert_iff]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (ih h)
  intro i j h
  exact le_antisymm (le_of_not_gt fun e => ZFSet.mem_irrefl _ (h ▸ lt j i e : num j ∈ num j))
    (le_of_not_gt fun e => ZFSet.mem_irrefl _ (h ▸ lt i j e : num j ∈ num j))

theorem Closed.num_mem (Z : Closed M) (i) : num i ∈ M := by
  induction i with
  | zero => exact Z.zero
  | succ _ ih => exact Z.insert ih ih

theorem finiteMem (Z : Closed M) (s : V) (hs : (s : Set V).Finite)
    (h : ∀ v ∈ s, v ∈ M) : s ∈ M := by
  suffices ∀ S : Set V, S.Finite → (∀ v ∈ S, v ∈ M) → ∃ t ∈ M, (t : Set V) = S by
    obtain ⟨t,ht,e⟩ := this s hs h
    exact SetLike.coe_injective e ▸ ht
  intro S hS
  induction S,hS using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨_,Z.zero,by ext; simp⟩
  | @insert i S _ _ ih =>
    intro hi
    obtain ⟨t,ht,rfl⟩ := ih fun _ e => hi _ (mem_insert_of_mem i e)
    exact ⟨_,Z.insert (hi i (mem_insert _ _)) ht, by ext; simp⟩

theorem finiteHas {I : Type*} [Finite I] {e : I → V} [Small.{0} I]
    (Z : Closed M) (h : ∀ i, e i ∈ M) : Has M e := by
  have k : (ZFSet.range e : Set V) = range e := Set.ext fun _ => ZFSet.mem_range
  refine ⟨_,finiteMem Z (ZFSet.range e) (k.symm ▸ finite_range e) ?_,fun _ => ZFSet.mem_range⟩
  intro v hv
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hv
  exact h i

def pack {I : Type} (e : I → V) (s : Set I) : V := ZFSet.range fun i : s => e i.val

theorem pack_inj {I : Type} {e : I → V} (hi : Function.Injective e) :
    Function.Injective (pack e) := by
  have iff (s : Set I) (i : I) : e i ∈ pack e s ↔ i ∈ s := by
    rw [pack,ZFSet.mem_range]
    exact ⟨fun ⟨j,h⟩ => hi h ▸ j.property, fun h => ⟨⟨i,h⟩,rfl⟩⟩
  intro s t h
  ext i
  rw [← iff, h, iff]

theorem pack_mem {I : Type} [Finite I] {e : I → V} (Z : Closed M)
    (h : ∀ i, e i ∈ M) (s : Set I) : pack e s ∈ M := by
  obtain ⟨u,hu,k⟩ := finiteHas (e := fun i : s => e i.val) Z (fun i => h i.val)
  have he : u = pack e s := ZFSet.ext fun v => (k v).trans ZFSet.mem_range.symm
  exact he ▸ hu

variable {n : ℕ}
def paint (a : Color n) : V := pack (pack (fun i : Fin n => num i.val)) a.val

theorem paint_inj : Function.Injective (paint (n := n)) :=
  fun _ _ h => Subtype.ext (pack_inj (pack_inj (num_inj.comp Fin.val_injective)) h)

theorem paint_mem (Z : Closed M) (a : Color n) : paint a ∈ M :=
  pack_mem Z (pack_mem (e := fun i : Fin n => num i.val) Z (fun i => Z.num_mem i.val)) a.val

/-- A tuple is the nested ordered pair of its entries, ending in the empty set. -/
def vec (c : A → V) : {m : ℕ} → (Fin m → A) → V
  | 0, _ => ∅
  | _+1, z => pair (c (z 0)) (vec c (fun i => z i.succ))

theorem vec_has (Z : Closed M) (hc : Has M c) (m : ℕ) :
    Has M (vec c (m := m)) := by
  induction m with
  | zero =>
    exact ⟨_,Z.insert Z.zero Z.zero, fun v => by
      rw [show insert (∅ : V) ∅ = ({∅} : V) from rfl, ZFSet.mem_singleton]
      exact ⟨fun e => ⟨Fin.elim0,e.symm⟩, fun ⟨_,e⟩ => e.symm⟩⟩
  | succ m ih =>
    obtain ⟨s,hs,h⟩ := Has.prod Z hc ih
    refine ⟨s,hs,fun v => (h v).trans ?_⟩
    constructor
    · rintro ⟨⟨a,z⟩,rfl⟩
      exact ⟨Fin.cons a z, by simp [vec,times]⟩
    · rintro ⟨z,rfl⟩
      exact ⟨(z 0,fun i => z i.succ),rfl⟩

theorem vec_entry {z : B → Fin n → A} (u : E M d (fun b => vec c (z b)))
    (i : Fin n) : E M d (fun b => c (z b i)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact E.fst (g := fun b => vec c (fun j : Fin n => z b j.succ)) u
    · exact ih (z := fun b j => z b j.succ) (.snd (f := fun b => c (z b 0)) u) j

def tuple (c : A → V) (z : Fin n ↪ A) := vec c z

theorem tuple_has (Z : Closed M) (hc : Has M c) (hi : Function.Injective c) (m : ℕ) :
    Has M (tuple c (n := m)) := by
  have h : D M (vec c (m := m)) (fun z => Function.Injective z) := by
    change D M _ (fun z : Fin m → A => ∀ i j, z i = z j → i = j)
    refine D.fin fun i => D.fin fun j => D.imp ?_ (.const _ _)
    have k := vec_entry (z := id) (M := M) (c := c) (E.arg (vec c (m := m)))
    exact (D.eq (k i) (k j)).congr fun _ => hi.eq_iff
  obtain ⟨s,hs,e⟩ := Z.sep (vec_has Z hc m) h
  exact ⟨s,hs, fun v => (e v).trans
    ⟨fun ⟨z,u,hz⟩ => ⟨⟨z,u⟩,hz⟩, fun ⟨z,hz⟩ => ⟨z,z.injective,hz⟩⟩⟩


theorem paintTest (Z : Closed M) {a : A → Color n} (u : E M c (fun x => paint (a x)))
    (s : Set (Fin n)) : D M c (fun x => s ∈ (a x).val) := by
  let k := pack (fun i : Fin n => num i.val)
  have hk : Function.Injective k := pack_inj (num_inj.comp Fin.val_injective)
  have h : k s ∈ M := pack_mem Z (fun i => Z.num_mem i.val) s
  apply (D.mem (.const h) u).congr
  intro x
  rw [paint,pack,ZFSet.mem_range]
  exact ⟨fun ⟨b,e⟩ => hk e ▸ b.property, fun e => ⟨⟨_,e⟩,rfl⟩⟩

def colorAt (t : V) (f : A → V) (z : Fin n ↪ A) : Color n := readout t.rank (f ∘ z)

/-- The graph itself belongs to M, on exactly the distinct tuples of the
arbitrary internal host. No countable rank bound is used. -/
theorem reader_graph {t : V} (Z : Closed M) (T : Tables M t)
    (hc : Has M c) (hi : Function.Injective c) (hf : Graph M c f)
    (ht : ∀ i, f i ∈ t) (m : ℕ) :
    Graph M (tuple c (n := m)) (fun z => paint (colorAt t f z)) := by
  let d := tuple c (n := m)
  let e (b : ULift.{1} (Color m)) := paint b.down
  let W := (Fin m ↪ A) × ULift.{1} (Color m)
  let u (a : W) := f ∘ a.1
  have he : Has.{1} M e := by
    obtain ⟨s,hs,h⟩ := finiteHas Z (paint_mem (n := m) Z)
    exact ⟨s,hs,fun v => (h v).trans ⟨fun ⟨b,hb⟩ => ⟨⟨b⟩,hb⟩,
      fun ⟨b,hb⟩ => ⟨b.down,hb⟩⟩⟩
  have k (i) : E M (times d e) (fun a => u a i) :=
    (E.ofGraph hf hi).sub (i := fun a : W => a.1 i)
      (vec_entry (c := c) (z := fun a : W => a.1) (E.left d e) i)
  have h : D M (times d e) (fun a => colorAt t f a.1 = a.2.down) := by
    simp only [Subtype.ext_iff]
    exact D.eqSets (T.readTest k (fun a i => ht (a.1 i)))
      (paintTest (a := fun v : W => v.2.down) Z (E.right d e))
  obtain ⟨s,hs,j⟩ := Z.sep (Has.prod Z (tuple_has Z hc hi m) he) h
  refine ⟨s,hs,fun v => (j v).trans ?_⟩
  constructor
  · rintro ⟨⟨z,⟨b⟩⟩,eq,rfl⟩
    change colorAt t f z = b at eq
    subst b
    exact ⟨z,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨(z,⟨colorAt t f z⟩),rfl,rfl⟩

theorem colorAt_perm (t : V) (f : A → V) (z : Fin n ↪ A) (σ : Equiv.Perm (Fin n)) :
    colorAt t f (Universal.reindex σ z) = σ • colorAt t f z :=
  Universal.readout_perm (f ∘ z) σ

theorem colorAt_bound {t s : V} (h : ∀ i, f i ∈ t) (k : ∀ i, f i ∈ s) (z : Fin n ↪ A) :
    colorAt t f z = colorAt s f z :=
  readout_bound (f ∘ z) (fun i => ZFSet.rank_lt_of_mem (h (z i)))
    (fun i => ZFSet.rank_lt_of_mem (k (z i)))


/-! ## Internal real lists

A real is its subset of the natural numbers. A list has a partial
enumeration with graph in M. Outside the domain the slots are blank.
-/

abbrev N := ULift.{1} ℕ
def number (k : N) := num k.down
def real (r : C) := pack num {i | r i = true}
def HC (M y : V) := ∃ u : N → V, Graph M number u ∧ range u = tc y

def Listed (M : V) (s : Set C) : Prop :=
  pack real s ∈ M ∧ ∃ (p : N → Prop) (r : N → C),
    Has M (fun i : {k // p k} => pair (number i.val) (real (r i.val))) ∧
    ∀ a, a ∈ s ↔ ∃ k, p k ∧ r k = a

theorem number_inj : Function.Injective number :=
  fun _ _ e => ULift.ext (num_inj e)

theorem real_inj : Function.Injective real := by
  intro x y h
  have e := pack_inj num_inj h
  funext i
  exact Bool.eq_iff_iff.mpr (Set.ext_iff.mp e i)

open scoped Classical in
def word (u : N → V) (a : V) : C := fun i => decide (u ⟨i⟩ ∈ a)

theorem word_inj {P : Set V} {u : N → V} (he : P ⊆ range u) :
    InjOn (word u) (supported P) := by
  intro a ha b hb eq
  apply ZFSet.ext
  intro y
  by_cases h : y ∈ P
  · obtain ⟨⟨i⟩,rfl⟩ := he h
    simpa [word] using congrArg (fun r : C => r i = true) eq
  · exact iff_of_false (fun k => h (ha _ k)) (fun k => h (hb _ k))

theorem word_expr (hn : Has M number) {u : N → V} (hu : Graph M number u)
    (v : E M c f) : E M c (fun a => real (word u (f a))) := by
  have k := E.right (M := M) c number
  have r := (E.ofGraph hu number_inj).sub (i := Prod.snd (α := A)) k
  refine E.collect hn k (D.mem r (v.lift number)) fun a z => ?_
  rw [real,pack,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨i,h⟩,rfl⟩
    exact ⟨⟨i⟩, by simpa [word] using h, rfl⟩
  · rintro ⟨⟨i⟩,h,rfl⟩
    exact ⟨⟨i, by simpa [word] using h⟩,rfl⟩

def row (u : N → V) (ξ : Ordinal.{0}) (x : V) := word u '' layer x ξ

theorem row_expr {t : V} (Z : Closed M) (T : Tables M t) (hn : Has M number)
    {u : N → V} (hu : Graph M number u) (v : E M c f)
    (ht : ∀ i, f i ∈ t) (w : El t) :
    E M c (fun i => pack real (row u w.val.rank (f i))) := by
  have b := T.atRank v (.const (Z.down w.property T.ht)) ht (fun _ => w.property)
  have a := E.right (M := M) c (val t)
  refine E.collect (elHas T.ht) (word_expr hn hu a) (D.mem a (b.lift _)) fun i z => ?_
  rw [pack,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨r,x,hx,rfl⟩,rfl⟩
    exact ⟨⟨x,T.contains (ht i) hx.1⟩, (Set.ext_iff.mp (T.bandEq (ht i) _) x).mpr hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨_,x.val,(Set.ext_iff.mp (T.bandEq (ht i) w.val.rank) x.val).mp hx,rfl⟩,rfl⟩


theorem rows_internal {t : V} (Z : Closed M) (T : Tables M t) (hn : Has M number)
    {u : N → V} (hu : Graph M number u) (hc : Has M c) (v : E M c f)
    (ht : ∀ i, f i ∈ t) (h : ∀ i, HC M (f i)) (w : El t) :
    Graph M c (fun i => pack real (row u w.val.rank (f i))) ∧
    ∀ i, Listed M (row u w.val.rank (f i)) := by
  have he := row_expr Z T hn hu v ht w
  refine ⟨he.graph Z hc, fun i => ⟨Has.mem Z (Z.image hc he) i, ?_⟩⟩
  obtain ⟨r,hr,er⟩ := h i
  have e := E.ofGraph hr number_inj
  let p (j : N) := r j ∈ layer (f i) w.val.rank
  have bandM := Has.mem Z (Z.image hc
    (T.atRank v (.const (Z.down w.property T.ht)) ht (fun _ => w.property))) i
  have hp : D M number p := (D.mem e (.const bandM)).congr fun j =>
    Set.ext_iff.mp (T.bandEq (ht i) w.val.rank) (r j)
  obtain ⟨s,hs,k⟩ := Z.sep hn hp
  have hw : Has M (fun j : {j // p j} => number j.val) :=
    ⟨s,hs, fun a => (k a).trans ⟨fun ⟨j,hj,h'⟩ => ⟨⟨j,hj⟩,h'⟩,
      fun ⟨j,h'⟩ => ⟨_,j.property,h'⟩⟩⟩
  refine ⟨p,word u ∘ r, E.graph Z hw
    ((word_expr hn hu e).sub (i := fun j : {j // p j} => j.val) (.arg _)), fun a => ?_⟩
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨j,rfl⟩ := (show x ∈ range r from er.symm ▸ hx.1)
    exact ⟨j,hx,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨r j,hj,rfl⟩

/-- Internal countability implies external countability by forgetting
the enumeration graph. The converse is never used. -/
theorem HC.count {x : V} (h : HC M x) : (tc x).Countable := by
  obtain ⟨r,_,er⟩ := h
  rw [← er]
  exact countable_range r

def level {t : V} (x : El t) : Iio t.rank := ⟨_,ZFSet.rank_lt_of_mem x.property⟩
theorem Tables.hit {t : V} (T : Tables M t) : Function.Surjective (level (t := t)) := by
  intro ξ
  obtain ⟨a,ha,u⟩ := ZFSet.lt_rank_iff.mp ξ.property
  induction a using ZFSet.inductionOn with
  | _ a ih =>
    rcases u.eq_or_lt with e | l
    · exact ⟨⟨a,ha⟩,Subtype.ext e.symm⟩
    obtain ⟨b,hb,v⟩ := ZFSet.lt_rank_iff.mp l
    exact ih b hb (T.down ha hb) v

def Selected (M t : V) (c f : A → V) : Prop :=
    ∃ (ξ : Iio t.rank) (u : N → V),
      IsLeast {η : Iio t.rank | Function.Injective fun a => layer (f a) η} ξ ∧
      (∀ η : Iio t.rank, η < ξ → ∀ a b, layer (f a) η = layer (f b) η) ∧
      Graph M number u ∧ (∃ a, range u = tc (f a)) ∧
      (∀ a, ∀ x ∈ layer (f a) ξ, ∀ b ∈ x, b ∈ range u) ∧
      let g := fun a => row u ξ.val (f a)
      Graph M c (fun a => pack real (g a)) ∧ (∀ a, Listed M (g a)) ∧
      Function.Injective g ∧ ∀ m, ∀ z : Fin m ↪ A,
        (colorAt t f z).val = closedShape (fun i => g (z i))

/-- The layer lift uses one internal enumeration of a *single* root.
The auxiliary external codes below are used only for the ordinal minimum. -/
theorem lift_layer {t : V} (Z : Closed M) (T : Tables M t) (hn : Has M number)
    [Nonempty A] (hc : Has M c) (hi : Function.Injective c) (hf : Graph M c f)
    (fi : Function.Injective f) (ht : ∀ i, f i ∈ t) (h : ∀ i, HC M (f i))
    (alt : ∀ ξ : Iio t.rank, (∀ a b, layer (f a) ξ = layer (f b) ξ) ∨
      Function.Injective fun a => layer (f a) ξ) :
    Selected M t c f := by
  unfold Selected
  have ex (a) : ∃ q : Code t.rank, root q = f a :=
    (code_iff _).mpr ⟨(h a).count,ZFSet.rank_lt_of_mem (ht a)⟩
  choose q eq using ex
  have eq' : (fun a => root (q a)) = f := funext eq
  have inj : Function.Injective (fun a => root (q a)) := eq'.symm ▸ fi
  obtain ⟨ξ,least,low,P,_,pool,bound⟩ := first_injective_layer q inj (by simpa only [eq] using alt)
  simp only [eq] at least low pool bound
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨u,hu,eu⟩ := h a
  have sub : P ⊆ range u := by
    rw [eu,pool a]
    exact iUnion₂_subset fun _ _ _ hz => hz.1
  obtain ⟨w,rfl⟩ := T.hit ξ
  obtain ⟨graph,list⟩ := rows_internal Z T hn hu hc (E.ofGraph hf hi) ht h w
  have codes := word_inj sub
  refine ⟨level w,u,least,low,hu,⟨a,eu⟩,fun i x hx y hy => sub (bound i x hx y hy),
    graph,list,?_,?_⟩
  · intro i j e
    exact least.1 ((codes.image_eq_image_iff (bound i) (bound j)).mp e)
  · intro m z
    have li : Function.Injective (slice (f ∘ z) (level w).val) := least.1.comp z.injective
    exact (readout_of_injective (β := t.rank) (ξ := level w)
      (fun η lt i j => low η lt (z i) (z j)) li).trans
        (closedShape_image (slice (f ∘ z) (level w).val)
          (codes.mono (iUnion_subset fun i => bound (z i)))).symm


/-! ## A well-ordered family of internal equality tests for the first pass -/

theorem filtered (Z : Closed M) (hc : Has M c) (u : E M c f) (h : D M c p) :
    ∃ s ∈ M, ∀ v : V, v ∈ s ↔ ∃ a, p a ∧ f a = v := by
  obtain ⟨s,hs,k⟩ := Z.sep hc h
  have a : Has M (fun i : {i // p i} => c i.val) :=
    ⟨s,hs, fun v => (k v).trans ⟨fun ⟨j,hj,h'⟩ => ⟨⟨j,hj⟩,h'⟩,
      fun ⟨j,h'⟩ => ⟨_,j.property,h'⟩⟩⟩
  obtain ⟨t,ht,e⟩ := Z.image a (u.sub (i := fun i : {i // p i} => i.val) (.arg _))
  exact ⟨t,ht,fun v => (e v).trans ⟨fun ⟨j,hj⟩ => ⟨_,j.property,hj⟩,
    fun ⟨j,hj,h'⟩ => ⟨⟨j,hj⟩,h'⟩⟩⟩

variable {t : V}

def key (t : V) (ξ : Iio t.rank) := t.sep (fun b => b.rank < ξ.val)

theorem Tables.keys (T : Tables M t) : Function.Injective (key t) := by
  have ne {ξ η : Iio t.rank} (l : ξ < η) : key t ξ ≠ key t η := by
    obtain ⟨a,rfl⟩ := T.hit ξ
    intro e
    have ha : a.val ∈ key t η := ZFSet.mem_sep.mpr ⟨a.property,l⟩
    rw [← e] at ha
    exact (lt_irrefl a.val.rank) (ZFSet.mem_sep.mp ha).2
  exact fun _ _ eq => le_antisymm (le_of_not_gt fun h => ne h eq.symm)
    (le_of_not_gt fun h => ne h eq)

theorem key_expr (T : Tables M t) : E M (val t) (key t ∘ level) := by
  have a := E.left (M := M) (val t) (val t)
  have b := E.right (M := M) (val t) (val t)
  refine E.collect (elHas T.ht) b
    (T.less b a (fun i => i.2.property) (fun i => i.1.property)) fun i v => ?_
  rw [Function.comp_apply,key,ZFSet.mem_sep]
  exact ⟨fun h => ⟨⟨v,h.1⟩,h.2,rfl⟩,by rintro ⟨j,u,rfl⟩; exact ⟨j.property,u⟩⟩

theorem rank_order (Z : Closed M) (T : Tables M t) :
    Has M (key t) ∧ Function.Injective (key t) ∧
      ∃ r ∈ M, ∀ ξ η, pair (key t ξ) (key t η) ∈ r ↔ ξ < η := by
  have a := E.left (M := M) (val t) (val t)
  have b := E.right (M := M) (val t) (val t)
  have u := key_expr T
  have h := elHas T.ht
  obtain ⟨v,hv,e⟩ := Z.image h u
  obtain ⟨r,hr,k⟩ := filtered Z (Has.prod Z h h)
    ((u.lift _).mk (u.sub (i := Prod.snd) b))
    (T.less a b (fun i => i.1.property) (fun i => i.2.property))
  refine ⟨⟨v,hv,fun x => (e x).trans ?_⟩, T.keys, r,hr,fun ξ η => (k _).trans ?_⟩
  · exact ⟨fun ⟨i,w⟩ => ⟨level i,w⟩, by
      rintro ⟨ξ,rfl⟩
      obtain ⟨i,rfl⟩ := T.hit ξ
      exact ⟨i,rfl⟩⟩
  · constructor
    · rintro ⟨⟨i,j⟩,l,eq⟩
      obtain ⟨u',v'⟩ := ZFSet.pair_injective eq
      rw [← T.keys u', ← T.keys v']
      exact l
    · obtain ⟨i,rfl⟩ := T.hit ξ
      obtain ⟨j,rfl⟩ := T.hit η
      exact fun l => ⟨(i,j),l,rfl⟩

def Flags (M t : V) (c f : A → V) := ∃ s ∈ M, ∀ ξ a b,
  pair (key t ξ) (pair (c a) (c b)) ∈ s ↔ layer (f a) ξ.val = layer (f b) ξ.val

theorem flags (Z : Closed M) (T : Tables M t) (hc : Has M c)
    (hi : Function.Injective c) (hf : Graph M c f) (ht : ∀ i, f i ∈ t) : Flags M t c f := by
  have e := E.ofGraph hf hi
  have a := e.lift c
  have b := e.sub (i := Prod.snd (α := A)) (E.right c c)
  have w := E.right (M := M) (times c c) (val t)
  have k := (key_expr T).sub (i := Prod.snd) w
  have l := T.atRank (a.lift _) w (fun i => ht i.1.1) (fun i => i.2.property)
  have r := T.atRank (b.lift _) w (fun i => ht i.1.2) (fun i => i.2.property)
  obtain ⟨s,hs,h⟩ := filtered Z (Has.prod Z (Has.prod Z hc hc) (elHas T.ht))
    (k.mk (E.left _ _)) (.eq l r)
  refine ⟨s,hs,fun ξ i j => (h _).trans ?_⟩
  constructor
  · rintro ⟨⟨⟨x,y⟩,v⟩,eq,he⟩
    obtain ⟨u,d'⟩ := ZFSet.pair_injective he
    obtain ⟨m,n'⟩ := ZFSet.pair_injective d'
    rw [← hi m, ← hi n', ← T.keys u]
    exact (T.bandEq (ht x) _).symm.trans
      ((congrArg (fun b : V => (b : Set V)) eq).trans (T.bandEq (ht y) _))
  · obtain ⟨v,rfl⟩ := T.hit ξ
    intro he
    exact ⟨((i,j),v),SetLike.coe_injective
      ((T.bandEq (ht i) _).trans (he.trans (T.bandEq (ht j) _).symm)),rfl⟩


theorem tuple_inj (hi : Function.Injective c) :
    Function.Injective (tuple c (n := n)) := by
  suffices Function.Injective (vec c (m := n)) from fun _ _ e =>
    Function.Embedding.ext (congrFun (this e))
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro z w h
    obtain ⟨a,b⟩ := ZFSet.pair_injective h
    exact funext (Fin.cases (hi a) (congrFun (ih b)))

def orbitCode (o : Orbit n) := pack paint {a | orbit a = o}

theorem orbit_inj : Function.Injective (orbitCode (n := n)) := by
  intro o p h
  obtain ⟨a,rfl⟩ := orbit_surjective _ o
  exact (Set.ext_iff.mp (pack_inj paint_inj h) a).mp rfl

def entries (c : A → V) (S : powersetCard A n) : V :=
  ZFSet.range fun i => c ((Function.surjInv (powersetCard.ofFinEmb_surjective n A) S) i)

theorem mem_entries (S : powersetCard A n) (v : V) :
    v ∈ entries c S ↔ ∃ a ∈ (S : Set A), c a = v := by
  let z := Function.surjInv (powersetCard.ofFinEmb_surjective n A) S
  have e : range z = (S : Set A) := by
    rw [← powersetCard.coe_ofFinEmb]
    exact congrArg SetLike.coe (Function.surjInv_eq _ _)
  rw [entries,ZFSet.mem_range,← e]
  exact ⟨fun ⟨i,h⟩ => ⟨z i,mem_range_self i,h⟩,by rintro ⟨_,⟨i,rfl⟩,h⟩; exact ⟨i,h⟩⟩

/-- The graph on actual finite subsets, with values the orbits as sets. -/
theorem unordered_graph (Z : Closed M) (hc : Has M c) (hi : Function.Injective c)
    (r : (Fin n ↪ A) → Color n) (hr : Graph M (tuple c) (fun z => paint (r z)))
    (hp : ∀ σ z, r (Universal.reindex σ z) = σ • r z) :
    Graph M (entries c) (fun S => orbitCode (Universal.descend r S)) := by
  have u := E.ofGraph hr (tuple_inj hi)
  have fin : Has M (fun a : Color n => pair (paint a) (orbitCode (orbit a))) := by
    apply finiteHas Z
    intro a
    have v := paint_mem Z a
    have w := pack_mem Z (paint_mem Z) {b | orbit b = orbit a}
    exact Z.insert (Z.insert v Z.zero) (Z.insert (Z.insert v (Z.insert w Z.zero)) Z.zero)
  obtain ⟨b,hb,k⟩ := fin
  have e : E M (tuple c) (fun z => orbitCode (orbit (r z))) := by
    refine u.app hb fun z y => (k _).trans ?_
    constructor
    · rintro ⟨a,h⟩
      obtain ⟨h1,h2⟩ := ZFSet.pair_injective h
      exact h2.symm.trans (congrArg (orbitCode ∘ orbit) (paint_inj h1))
    · rintro rfl
      exact ⟨r z,rfl⟩
  have d : E M (tuple c) (fun z => entries c (powersetCard.ofFinEmb n A z)) := by
    have a := E.right (M := M) (tuple c (n := n)) c
    have j (i : Fin n) := vec_entry (M := M) (c := c)
      (z := fun z : Fin n ↪ A => z) (E.arg (tuple c)) i
    have q : D M (times (tuple c) c) (fun x : (Fin n ↪ A) × A => x.2 ∈ range x.1) := by
      simp only [mem_range,← not_forall_not]
      exact D.neg (D.fin fun i => D.neg ((D.eq ((j i).lift c) a).congr fun _ => hi.eq_iff))
    refine E.collect hc a q fun z x => ?_
    rw [mem_entries,powersetCard.coe_ofFinEmb]
  obtain ⟨s,hs,p⟩ := Z.image (tuple_has Z hc hi n) (d.mk e)
  refine ⟨s,hs,fun x => (p x).trans ?_⟩
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨powersetCard.ofFinEmb n A z,by simp only [Universal.descend_apply r hp]⟩
  · rintro ⟨S,rfl⟩
    obtain ⟨z,rfl⟩ := powersetCard.ofFinEmb_surjective n A S
    exact ⟨z,by simp only [Universal.descend_apply r hp]⟩


/-- The internal infinite-range domain. Each incoming graph on this
domain codes its full set of inputs, by projection. -/
abbrev Domain (M : V) := ULift.{1} {s : Set C // Listed M s ∧ s.Infinite}
def base (M : V) (x : Domain M) := pack real x.down.val

theorem base_inj (M : V) : Function.Injective (base M) :=
  fun _ _ e => ULift.ext (Subtype.ext (pack_inj real_inj e))

theorem domain_ne (Z : Closed M) (hn : Has M number) : Nonempty (Domain M) := by
  let r := word number ∘ number
  have sub (i : ℕ) : num i ∈ supported (range number) := by
    induction i with
    | zero => exact fun b h => (ZFSet.notMem_empty b h).elim
    | succ i ih =>
      intro b h
      rcases ZFSet.mem_insert_iff.mp h with e | e
      · exact ⟨⟨i⟩,e.symm⟩
      · exact ih b e
  have inj : Function.Injective r := fun i j e =>
    number_inj (word_inj (Subset.refl (range number)) (sub i.down) (sub j.down) e)
  have e := E.arg (M := M) number
  have w := word_expr hn (E.graph Z hn e) e
  obtain ⟨s,hs,k⟩ := Z.image hn w
  have eq : s = pack real (range r) := by
    apply ZFSet.ext
    intro v
    rw [k,pack,ZFSet.mem_range]
    exact ⟨fun ⟨i,h⟩ => ⟨⟨_,mem_range_self i⟩,h⟩,by rintro ⟨⟨_,i,rfl⟩,h⟩; exact ⟨i,h⟩⟩
  refine ⟨⟨⟨range r,⟨eq ▸ hs,fun _ => True,r,?_,?_⟩,infinite_range_of_injective inj⟩⟩⟩
  · obtain ⟨b,hb,j⟩ := E.graph Z hn w
    exact ⟨b,hb,fun v => (j v).trans
      ⟨fun ⟨i,h⟩ => ⟨⟨i,trivial⟩,h⟩,fun ⟨i,h⟩ => ⟨i.val,h⟩⟩⟩
  · intro a
    simp only [mem_range,true_and]

/-- Internal counterpart of lines 400–414. The order and all readers are
fixed for the host before quantifying over arbitrary internal injections.
Only the list selection uses the simultaneous unary alternatives. -/
theorem internal_reader (Z : Closed M) (hn : Has M number) (hc : Has M c)
    (hi : Function.Injective c) (hf : Graph M c f) (fi : Function.Injective f)
    (hh : ∀ a, HC M (f a)) :
    ∃ t, Tables M t ∧ (∀ a, f a ∈ t) ∧
      Has M (key t) ∧ Function.Injective (key t) ∧
      (∃ r ∈ M, ∀ ξ η, pair (key t ξ) (key t η) ∈ r ↔ ξ < η) ∧
      (∀ m, let r := colorAt (n := m) t f
            Graph M (tuple c) (paint ∘ r) ∧
            Graph M (entries c) (orbitCode ∘ Universal.descend r) ∧
            ∀ σ z, r (Universal.reindex σ z) = σ • r z) ∧
      ∀ j : Domain M ↪ A, Graph M (base M) (c ∘ j) →
        Has M (base M) ∧ Flags M t (base M) (f ∘ j) ∧
        ((∀ ξ : Iio t.rank, (∀ a b, layer (f (j a)) ξ = layer (f (j b)) ξ) ∨
          Function.Injective fun a => layer (f (j a)) ξ) → Selected M t (base M) (f ∘ j)) := by
  obtain ⟨s,T,ht⟩ := tables Z (Z.image hc (E.ofGraph hf hi))
  obtain ⟨hk,ik,ord⟩ := rank_order Z T
  refine ⟨s,T,ht,hk,ik,ord,fun m => ?_,fun j hj => ?_⟩
  · have h := reader_graph Z T hc hi hf ht m
    have p := fun σ z => colorAt_perm (n := m) s f z σ
    exact ⟨h,unordered_graph Z hc hi _ h p,p⟩
  · let : Nonempty (Domain M) := domain_ne Z hn
    have hb : Has M (base M) := Z.image hj (.fst (g := c ∘ j) (.arg _))
    have g := (E.ofGraph hf hi).sub (i := j) (E.ofGraph hj (base_inj M))
    have r := g.graph Z hb
    exact ⟨hb,flags Z T hb (base_inj M) r (fun i => ht (j i)),
      lift_layer Z T hn hb (base_inj M) r (fi.comp j.injective)
        (fun i => ht (j i)) (fun i => hh (j i))⟩

end InvariantsUniversality.Inside

