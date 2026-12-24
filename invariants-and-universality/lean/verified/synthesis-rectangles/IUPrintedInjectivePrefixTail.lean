import IUPrintedIntervalDegrees
import Mathlib.Topology.Baire.CompleteMetrizable

/-! The exact injective-prefix matching prerequisite to Chapter 4.1.1. -/
universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function MeasureTheory Order
noncomputable section

def injectivePrefixValues {a : Ordinal.{u}} (D : DiagramSpec a) (b : Ordinal.{u})
    (x : Diagram D) : Prop :=
  ∀ r : Rank a, r.1 < b → ∀ i j, vertexEq D x x r i j → i = j

theorem crossVertex_uniqueRight {a : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {D : DiagramSpec a} {r : Rank a} {x y : Diagram D}
    (hy : ∀ i j, vertexEq D y y r i j → i = j) {i j k : ℕ}
    (h : vertexEq D x y r i j) (h' : vertexEq D x y r i k) : j = k := by
  let E := (readsFullVertex L hc D r).equivalence
  have h₁ : VertexComparison D id r (x,i) (y,j) := h
  have h₂ : VertexComparison D id r (x,i) (y,k) := h'
  exact hy j k (E.trans (E.symm h₁) h₂)

theorem crossVertex_uniqueLeft {a : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {D : DiagramSpec a} {r : Rank a} {x y : Diagram D}
    (hx : ∀ i j, vertexEq D x x r i j → i = j) {i j k : ℕ}
    (h : vertexEq D x y r i k) (h' : vertexEq D x y r j k) : i = j := by
  let E := (readsFullVertex L hc D r).equivalence
  have h₁ : VertexComparison D id r (x,i) (y,k) := h
  have h₂ : VertexComparison D id r (x,j) (y,k) := h'
  exact hx i j (E.trans h₁ (E.symm h₂))

def vertexMatching {a : Ordinal.{u}} (L : LadderSystem.{u}) (hc : Countable (Iio a))
    {D : DiagramSpec a} {r : Rank a} {x y : Diagram D}
    (hx : ∀ i j, vertexEq D x x r i j → i = j)
    (hy : ∀ i j, vertexEq D y y r i j → i = j)
    (h : rosterEq D x y r) : ℕ ≃ ℕ := by
  let f (n : ℕ) := (h.1 n).choose
  have hf (n) : vertexEq D x y r n (f n) := (h.1 n).choose_spec
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro n m e
    exact crossVertex_uniqueLeft L hc hx (hf n) (e.symm ▸ hf m)
  · intro m
    obtain ⟨n,hn⟩ := h.2 m
    exact ⟨n,crossVertex_uniqueRight L hc hy (hf n) hn⟩

theorem vertexMatching_iff {a : Ordinal.{u}} (L : LadderSystem.{u}) (hc : Countable (Iio a))
    {D : DiagramSpec a} {r : Rank a} {x y : Diagram D}
    (hx : ∀ i j, vertexEq D x x r i j → i = j)
    (hy : ∀ i j, vertexEq D y y r i j → i = j)
    (h : rosterEq D x y r) (i j : ℕ) :
    vertexEq D x y r i j ↔ j = vertexMatching L hc hx hy h i := by
  have hi : vertexEq D x y r i (vertexMatching L hc hx hy h i) := (h.1 i).choose_spec
  exact ⟨fun h => crossVertex_uniqueRight L hc hy h hi,fun e => e.symm ▸ hi⟩

def ShapeIncidence {a : Ordinal.{u}} {r : Rank a} (shape : Shape r)
    (M : Before r → ℕ ≃ ℕ) (x y : shape.Entry) (i j : ℕ) : Prop :=
  match shape with
  | .base _ => x = y
  | .successor p _ parent =>
    (∀ n, x n = y (M p n)) ∧
      match parent with
      | none => True
      | some par => par.parent j = M par.rank (par.parent i)
  | .limit _ ladder code =>
    ∀ n, prefixRead n (code n) y = M (ladder n) (prefixRead n (code n) x)

/-- Equality of paired vertex values is exactly preservation of
local bits, parent incidences and finite-prefix path incidences
when the earlier matching of vertices is unique. -/
theorem shapeEq_iff_incidence {a : Ordinal.{u}} {r : Rank a} (shape : Shape r)
    (R : Before r → ℕ → ℕ → Prop) (M : Before r → ℕ ≃ ℕ)
    (hM : ∀ p n m, R p n m ↔ m = M p n)
    (x y : shape.Entry) (i j : ℕ) :
    shapeEq shape R x y i j ↔ ShapeIncidence shape M x y i j := by
  cases shape with
  | base => rfl
  | successor p he parent =>
    have hrow : neighborEq (R p) x y ↔ ∀ n, x n = y (M p n) := by
      constructor
      · intro ⟨h,h'⟩ n
        have h₁ (hx : x n = true) : y (M p n) = true := by
          obtain ⟨m,hm,hmatch⟩ := h n hx
          exact (hM p n m).1 hmatch ▸ hm
        have h₂ (hy : y (M p n) = true) : x n = true := by
          obtain ⟨m,hm,hmatch⟩ := h' (M p n) hy
          exact ((M p).injective ((hM p m (M p n)).1 hmatch)).symm ▸ hm
        cases hx : x n <;> cases hy : y (M p n) <;> simp_all
      · intro h
        constructor
        · intro n hn
          exact ⟨M p n,(h n).symm.trans hn,(hM p n _).2 rfl⟩
        · intro m hm
          let n := (M p).symm m
          have e : M p n = m := (M p).apply_symm_apply m
          exact ⟨n,(h n).trans (e.symm ▸ hm),(hM p n m).2 e.symm⟩
    apply and_congr hrow
    cases parent with
    | none => exact Iff.rfl
    | some p => exact hM p.rank _ _
  | limit hl ladder code =>
    exact ⟨fun h n => (hM (ladder n) _ _).1 (h n),fun h n => (hM (ladder n) _ _).2 (h n)⟩

structure PrefixMatching {a : Ordinal.{u}} (D : DiagramSpec a) (b : Ordinal.{u})
    (x y : Diagram D) where
  perm : ∀ r : Rank a, r.1 < b → ℕ ≃ ℕ
  matchesValue : ∀ r hr i j, vertexEq D x y r i j ↔ j = perm r hr i
  incidence : ∀ r hr i, ShapeIncidence (D.shape r)
    (fun p => perm p.1 (p.2.trans hr)) (x r i) (y r (perm r hr i)) i (perm r hr i)

def injectivePrefixMatching {a : Ordinal.{u}} (L : LadderSystem.{u}) (hc : Countable (Iio a))
    (D : DiagramSpec a) (b : Ordinal.{u}) (x y : Diagram D)
    (hx : injectivePrefixValues D b x) (hy : injectivePrefixValues D b y)
    (h : Prefix D b x y) : PrefixMatching D b x y where
  perm := fun r hr => vertexMatching L hc (hx r hr) (hy r hr) (h r hr)
  matchesValue := fun r hr => vertexMatching_iff L hc (hx r hr) (hy r hr) (h r hr)
  incidence := by
    intro r hr i
    let M (p : Before r) := vertexMatching L hc (hx p.1 (p.2.trans hr))
      (hy p.1 (p.2.trans hr)) (h p.1 (p.2.trans hr))
    let m := vertexMatching L hc (hx r hr) (hy r hr) (h r hr) i
    have hM (p : Before r) (n j : ℕ) : vertexEq D x y p.1 n j ↔ j = M p n :=
      vertexMatching_iff L hc _ _ _ _ _
    exact (shapeEq_iff_incidence (D.shape r) (fun p => vertexEq D x y p.1) M hM
      (x r i) (y r m) i m).1 ((vertexEq_unfold D x y r i m).1
        ((vertexMatching_iff L hc _ _ _ i m).2 rfl))

theorem PrefixMatching.unique {a : Ordinal.{u}} {D : DiagramSpec a} {b : Ordinal.{u}}
    {x y : Diagram D} (M N : PrefixMatching D b x y) (r : Rank a) (h : r.1 < b) :
    M.perm r h = N.perm r h := by
  ext i
  exact (N.matchesValue r h i _).1 ((M.matchesValue r h i _).2 rfl)

/-- An actual rank permutation whose restrictions at address levels
are one coherent system of rooted-tree permutations. At limits the path
map is a homeomorphism and commutes with every named prefix. -/
structure RawReindexing {a : Ordinal.{u}} (D : DiagramSpec a) where
  perm : Rank a → ℕ ≃ ℕ
  paths : ∀ r hl ladder code, D.shape r = .limit hl ladder code → (ℕ → ℕ) ≃ₜ (ℕ → ℕ)
  parent : ∀ r (p : ParentSpec r), parentSpec (D.shape r) = some p → ∀ i,
    p.parent (perm r i) = perm p.rank.1 (p.parent i)
  path : ∀ r hl ladder code (e : D.shape r = .limit hl ladder code) (x : ℕ → ℕ) n,
    prefixRead n (code n) (paths r hl ladder code e x) =
      perm (ladder n).1 (prefixRead n (code n) x)

def RawReindexing.inverse {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D) :
    RawReindexing D where
  perm := fun r => (F.perm r).symm
  paths := fun r hl ladder code e => (F.paths r hl ladder code e).symm
  parent := by
    intro r p e i
    apply (F.perm p.rank.1).injective
    rw [Equiv.apply_symm_apply, ← F.parent r p e ((F.perm r).symm i),Equiv.apply_symm_apply]
  path := by
    intro r hl ladder code e x n
    apply (F.perm (ladder n).1).injective
    rw [Equiv.apply_symm_apply, ← F.path r hl ladder code e ((F.paths r hl ladder code e).symm x) n]
    rw [Homeomorph.apply_symm_apply]

def RawReindexing.entry {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    (r : Rank a) (s : Shape r) (h : D.shape r = s) (x : s.Entry) : s.Entry :=
  match s with
  | .base _ => x
  | .successor p _ _ => fun n => x ((F.perm p.1).symm n)
  | .limit hl ladder code => F.paths r hl ladder code h x

theorem RawReindexing.entryContinuous {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    (r : Rank a) (s : Shape r) (h : D.shape r = s) : Continuous (F.entry r s h) := by
  cases s with
  | base => exact continuous_id
  | successor p _ _ => exact continuous_pi fun n => continuous_apply ((F.perm p.1).symm n)
  | limit hl ladder code => exact (F.paths r hl ladder code h).continuous

theorem RawReindexing.entryInverse {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    (r : Rank a) (s : Shape r) (h : D.shape r = s) (x : s.Entry) :
    F.inverse.entry r s h (F.entry r s h x) = x := by
  cases s with
  | base => rfl
  | successor p _ _ =>
    funext n
    change x ((F.perm p.1).symm (F.perm p.1 n)) = x n
    rw [Equiv.symm_apply_apply]
  | limit hl ladder code => exact (F.paths r hl ladder code h).symm_apply_apply x

theorem RawReindexing.inverseEntry {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    (r : Rank a) (s : Shape r) (h : D.shape r = s) (x : s.Entry) :
    F.entry r s h (F.inverse.entry r s h x) = x := by
  cases s with
  | base => rfl
  | successor p _ _ =>
    funext n
    change x (F.perm p.1 ((F.perm p.1).symm n)) = x n
    rw [Equiv.apply_symm_apply]
  | limit hl ladder code => exact (F.paths r hl ladder code h).apply_symm_apply x

def RawReindexing.map {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    (x : Diagram D) : Diagram D :=
  fun r i => F.entry r (D.shape r) rfl (x r ((F.perm r).symm i))

theorem RawReindexing.mapContinuous {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D) :
    Continuous F.map :=
  continuous_pi fun r => continuous_pi fun i =>
    (F.entryContinuous r (D.shape r) rfl).comp
      ((continuous_apply ((F.perm r).symm i)).comp (continuous_apply r))

theorem RawReindexing.mapInverse {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    (x : Diagram D) : F.inverse.map (F.map x) = x := by
  funext r i
  change F.inverse.entry r (D.shape r) rfl
    (F.entry r (D.shape r) rfl (x r ((F.perm r).symm (F.perm r i)))) = x r i
  rw [Equiv.symm_apply_apply,F.entryInverse]

theorem RawReindexing.inverseMap {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    (x : Diagram D) : F.map (F.inverse.map x) = x := by
  funext r i
  change F.entry r (D.shape r) rfl
    (F.inverse.entry r (D.shape r) rfl (x r (F.perm r ((F.perm r).symm i)))) = x r i
  rw [Equiv.apply_symm_apply,F.inverseEntry]

def RawReindexing.homeomorph {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D) :
    Diagram D ≃ₜ Diagram D where
  toFun := F.map
  invFun := F.inverse.map
  left_inv := F.mapInverse
  right_inv := F.inverseMap
  continuous_toFun := F.mapContinuous
  continuous_invFun := F.inverse.mapContinuous

theorem shapeEq_of_incidence {a : Ordinal.{u}} {r : Rank a} (shape : Shape r)
    (R : Before r → ℕ → ℕ → Prop) (M : Before r → ℕ ≃ ℕ)
    (hM : ∀ p n, R p n (M p n))
    {x y : shape.Entry} {i j : ℕ}
    (h : ShapeIncidence shape M x y i j) : shapeEq shape R x y i j := by
  cases shape with
  | base => exact h
  | successor p e pa =>
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro n hn
      exact ⟨M p n,(h.1 n).symm.trans hn,hM p n⟩
    · intro m hm
      let n := (M p).symm m
      have e' : M p n = m := (M p).apply_symm_apply m
      exact ⟨n,(h.1 n).trans (e'.symm ▸ hm),e' ▸ hM p n⟩
    · cases pa with
      | none => trivial
      | some pa =>
        change R pa.rank (pa.parent i) (pa.parent j)
        rw [h.2]
        exact hM pa.rank (pa.parent i)
  | limit hl ladder code =>
    intro n
    exact (h n).symm ▸ hM (ladder n) (prefixRead n (code n) x)

theorem RawReindexing.entryIncidence {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    (r : Rank a) (s : Shape r) (e : D.shape r = s) (x : s.Entry) (i : ℕ) :
    ShapeIncidence s (fun p => F.perm p.1) x (F.entry r s e x) i (F.perm r i) := by
  cases s with
  | base => rfl
  | successor p _ parent =>
    constructor
    · intro n
      change x n = x ((F.perm p.1).symm (F.perm p.1 n))
      rw [Equiv.symm_apply_apply]
    · cases parent with
      | none => trivial
      | some par => exact F.parent r par (by rw [e]; rfl) i
  | limit hl ladder code => exact F.path r hl ladder code e x

theorem RawReindexing.matchVertex {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    (x : Diagram D) : ∀ (r : Rank a) i, vertexEq D x (F.map x) r i (F.perm r i) := by
  have wf : WellFounded (fun r s : Rank a => r.1 < s.1) := InvImage.wf Subtype.val wellFounded_lt
  intro r
  induction r using wf.induction with
  | h r ih =>
    intro i
    have t := (vertexEq_unfold D x (F.map x) r i (F.perm r i)).2
    apply t
    change shapeEq (D.shape r) (fun q => vertexEq D x (F.map x) q.1) (x r i)
      (F.entry r (D.shape r) rfl (x r ((F.perm r).symm (F.perm r i)))) i (F.perm r i)
    rw [Equiv.symm_apply_apply]
    exact shapeEq_of_incidence (D.shape r) _ (fun q => F.perm q.1)
      (fun q => ih q.1 q.2) (F.entryIncidence r (D.shape r) rfl (x r i) i)

theorem RawReindexing.prefixRelated {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    (x : Diagram D) (b : Ordinal.{u}) : Prefix D b x (F.map x) := by
  intro r _
  refine ⟨fun i => ⟨F.perm r i,F.matchVertex x r i⟩,fun j => ⟨(F.perm r).symm j,?_⟩⟩
  have h := F.matchVertex x r ((F.perm r).symm j)
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem RawReindexing.preservesPrefix {a : Ordinal.{u}} {D : DiagramSpec a}
    (F : RawReindexing D) (L : LadderSystem.{u}) (hc : Countable (Iio a))
    (b : Ordinal.{u}) (x y : Diagram D) :
    Prefix D b x y ↔ Prefix D b (F.map x) (F.map y) := by
  let e := prefixEquivalence L hc D b
  have hx := F.prefixRelated x b
  have hy := F.prefixRelated y b
  exact ⟨fun h => e.trans (e.symm hx) (e.trans h hy),fun h => e.trans hx (e.trans h (e.symm hy))⟩

theorem RawReindexing.matchesEntry {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    (r : Rank a) (s : Shape r) (e : D.shape r = s) {x y : s.Entry} {i j : ℕ}
    (h : ShapeIncidence s (fun p => F.perm p.1) x y i j) : F.entry r s e x = y := by
  cases s with
  | base => exact h
  | successor p e parent =>
    funext n
    change x ((F.perm p.1).symm n) = y n
    exact (h.1 _).trans (congrArg y ((F.perm p.1).apply_symm_apply n))
  | limit hl ladder code =>
    funext n
    have hh := (h n).trans (F.path r hl ladder code e x n).symm
    have hv := (code n).injective hh
    exact (congrFun hv (Fin.last n)).symm

theorem RawReindexing.agreesOnPrefix {a b : Ordinal.{u}} {D : DiagramSpec a}
    {x y : Diagram D} (M : PrefixMatching D b x y) (F : RawReindexing D)
    (hF : ∀ r hr, F.perm r = M.perm r hr) (r : Rank a) (hr : r.1 < b) :
    F.map x r = y r := by
  have h (i) : F.map x r (F.perm r i) = y r (F.perm r i) := by
    change F.entry r (D.shape r) rfl (x r ((F.perm r).symm (F.perm r i))) = _
    rw [Equiv.symm_apply_apply]
    apply F.matchesEntry r (D.shape r) rfl (i := i) (j := F.perm r i)
    have hm := M.incidence r hr i
    have hM : (fun p : Before r => F.perm p.1) =
        (fun p : Before r => M.perm p.1 (p.2.trans hr)) := funext fun p => hF _ _
    rw [hM,hF r hr]
    exact hm
  funext j
  obtain ⟨i,rfl⟩ := (F.perm r).surjective j
  exact h i

abbrev RawTail {a : Ordinal.{u}} (D : DiagramSpec a) (b : Ordinal.{u}) (x : Diagram D) :=
  {z : Diagram D // ∀ r : Rank a, r.1 < b → z r = x r}

theorem RawReindexing.localMap {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    {x y : Diagram D} (r : Rank a) (h : x r = y r) : F.map x r = F.map y r := by
  funext i
  change F.entry r _ rfl (x r _) = F.entry r _ rfl (y r _)
  rw [h]

/-- The actual raw tails are homeomorphic when the prefix matching has
been extended to a coherent rooted-tree reindexing. No Borel selection
of reindexings is assumed or needed. -/
def RawReindexing.tailHomeomorph {a b : Ordinal.{u}} {D : DiagramSpec a} {x y : Diagram D}
    (M : PrefixMatching D b x y) (F : RawReindexing D)
    (hF : ∀ r hr, F.perm r = M.perm r hr) : RawTail D b x ≃ₜ RawTail D b y where
  toFun z := ⟨F.map z.1,fun r hr => (F.localMap r (z.2 r hr)).trans (F.agreesOnPrefix M hF r hr)⟩
  invFun z := ⟨F.inverse.map z.1,fun r hr =>
    (F.inverse.localMap r ((z.2 r hr).trans (F.agreesOnPrefix M hF r hr).symm)).trans
      (congrFun (F.mapInverse x) r)⟩
  left_inv z := Subtype.ext (F.mapInverse z.1)
  right_inv z := Subtype.ext (F.inverseMap z.1)
  continuous_toFun := (F.mapContinuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (F.inverse.mapContinuous.comp continuous_subtype_val).subtype_mk _

theorem RawReindexing.tailHomeomorph_preserves {a b : Ordinal.{u}} {D : DiagramSpec a}
    {x y : Diagram D} (M : PrefixMatching D b x y) (F : RawReindexing D)
    (hF : ∀ r hr, F.perm r = M.perm r hr)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) (s : Ordinal.{u})
    (u v : RawTail D b x) :
    Prefix D s u.1 v.1 ↔
      Prefix D s (F.tailHomeomorph M hF u).1 (F.tailHomeomorph M hF v).1 :=
  F.preservesPrefix L hc s u.1 v.1

abbrev Word (n : ℕ) := Fin n → ℕ

def wordSplit (n : ℕ) : Word (n+1) ≃ Word n × ℕ where
  toFun x := (Fin.init x,x (Fin.last n))
  invFun x := Fin.snoc x.1 x.2
  left_inv := Fin.snoc_init_self
  right_inv := fun x => by rcases x with ⟨x,n⟩; simp only [Fin.init_snoc,Fin.snoc_last]

def warpPair {A B : Type*} (f : A ≃ B) (g : A → ℕ ≃ ℕ) : (A × ℕ) ≃ B × ℕ where
  toFun x := (f x.1,g x.1 x.2)
  invFun y := (f.symm y.1,(g (f.symm y.1)).symm y.2)
  left_inv := by rintro ⟨x,n⟩; simp
  right_inv := by rintro ⟨y,n⟩; simp

/-- A rooted-tree permutation is obtained from the child permutation at
each finite word. The construction is explicitly coherent on levels. -/
def wordWarp (g : ∀ n, Word n → ℕ ≃ ℕ) : ∀ n, Word n ≃ Word n
  | 0 => Equiv.refl _
  | n+1 => (wordSplit n).trans ((warpPair (wordWarp g n) (g n)).trans (wordSplit n).symm)

theorem wordWarp_snoc (g : ∀ n, Word n → ℕ ≃ ℕ) (n) (p : Word n) (i : ℕ) :
    wordWarp g (n+1) (Fin.snoc p i) = Fin.snoc (wordWarp g n p) (g n p i) := by
  simp [wordWarp, wordSplit, warpPair]

theorem wordWarp_init (g : ∀ n, Word n → ℕ ≃ ℕ) (n) (p : Word (n+1)) :
    Fin.init (wordWarp g (n+1) p) = wordWarp g n (Fin.init p) := by
  conv_lhs =>
    rw [← Fin.snoc_init_self p,wordWarp_snoc,Fin.init_snoc]

theorem wordWarp_inv_init (g : ∀ n, Word n → ℕ ≃ ℕ) (n) (p : Word (n+1)) :
    Fin.init ((wordWarp g (n+1)).symm p) = (wordWarp g n).symm (Fin.init p) := by
  apply (wordWarp g n).injective
  rw [Equiv.apply_symm_apply,← wordWarp_init,Equiv.apply_symm_apply]

def pathPrefix (n : ℕ) (x : ℕ → ℕ) : Word n := fun k => x k

theorem pathPrefix_snoc (n : ℕ) (x : ℕ → ℕ) :
    pathPrefix (n+1) x = Fin.snoc (pathPrefix n x) (x n) := by
  funext i
  exact Fin.lastCases (by simp [pathPrefix]) (fun j => by simp [pathPrefix]) i

def pathWarp (g : ∀ n, Word n → ℕ ≃ ℕ) (x : ℕ → ℕ) (n : ℕ) : ℕ :=
  g n (pathPrefix n x) (x n)

def inversePathWarp (g : ∀ n, Word n → ℕ ≃ ℕ) (z : ℕ → ℕ) (n : ℕ) : ℕ :=
  (wordWarp g (n+1)).symm (pathPrefix (n+1) z) (Fin.last n)

theorem pathWarp_prefix (g : ∀ n, Word n → ℕ ≃ ℕ) (x : ℕ → ℕ) (n : ℕ) :
    pathPrefix n (pathWarp g x) = wordWarp g n (pathPrefix n x) := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [pathPrefix_snoc n (pathWarp g x), pathPrefix_snoc n x,wordWarp_snoc,ih]
    rfl

theorem inversePathWarp_prefix (g : ∀ n, Word n → ℕ ≃ ℕ) (z : ℕ → ℕ) (n : ℕ) :
    pathPrefix n (inversePathWarp g z) = (wordWarp g n).symm (pathPrefix n z) := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [pathPrefix_snoc n (inversePathWarp g z),ih]
    change (@Fin.snoc n (fun _ => ℕ)) ((wordWarp g n).symm (pathPrefix n z))
      ((wordWarp g (n+1)).symm (pathPrefix (n+1) z) (Fin.last n)) = _
    have h : Fin.init (pathPrefix (n+1) z) = pathPrefix n z := rfl
    rw [← h,← wordWarp_inv_init,Fin.snoc_init_self]

theorem pathWarp_continuous (g : ∀ n, Word n → ℕ ≃ ℕ) : Continuous (pathWarp g) := by
  apply continuous_pi
  intro n
  let H (p : Word (n+1)) := g n (Fin.init p) (p (Fin.last n))
  have hH : Continuous H := continuous_of_discreteTopology
  have hp : Continuous (pathPrefix (n+1)) := continuous_pi fun k => continuous_apply k.1
  exact hH.comp hp

theorem inversePathWarp_continuous (g : ∀ n, Word n → ℕ ≃ ℕ) : Continuous (inversePathWarp g) := by
  apply continuous_pi
  intro n
  let H (p : Word (n+1)) := (wordWarp g (n+1)).symm p (Fin.last n)
  have hH : Continuous H := continuous_of_discreteTopology
  have hp : Continuous (pathPrefix (n+1)) := continuous_pi fun k => continuous_apply k.1
  exact hH.comp hp

def pathWarpHomeomorph (g : ∀ n, Word n → ℕ ≃ ℕ) : (ℕ → ℕ) ≃ₜ (ℕ → ℕ) where
  toFun := pathWarp g
  invFun := inversePathWarp g
  left_inv := by
    intro x
    funext n
    change (wordWarp g (n+1)).symm (pathPrefix (n+1) (pathWarp g x)) (Fin.last n) = x n
    rw [pathWarp_prefix,Equiv.symm_apply_apply]
    rfl
  right_inv := by
    intro y
    funext n
    have H := pathWarp_prefix g (inversePathWarp g y) (n+1)
    rw [inversePathWarp_prefix,Equiv.apply_symm_apply] at H
    exact congrFun H (Fin.last n)
  continuous_toFun := pathWarp_continuous g
  continuous_invFun := inversePathWarp_continuous g

/-- Restrict a child-level permutation to one parent fiber. -/
def childrenFiberPerm {n : ℕ} (e : Word (n+1) ≃ Word (n+1)) (base : Word n ≃ Word n)
    (h : ∀ x, Fin.init (e x) = base (Fin.init x)) (p : Word n) : ℕ ≃ ℕ where
  toFun i := e (Fin.snoc p i) (Fin.last n)
  invFun j := e.symm (Fin.snoc (base p) j) (Fin.last n)
  left_inv := by
    intro i
    have e' := h (Fin.snoc p i)
    rw [Fin.init_snoc] at e'
    change e.symm (Fin.snoc (base p) (e (Fin.snoc p i) (Fin.last n))) (Fin.last n) = i
    rw [← e',Fin.snoc_init_self,Equiv.symm_apply_apply,Fin.snoc_last]
  right_inv := by
    intro j
    have e' := h (e.symm (Fin.snoc (base p) j))
    rw [Equiv.apply_symm_apply,Fin.init_snoc] at e'
    have k : Fin.init (e.symm (Fin.snoc (base p) j)) = p := base.injective e'.symm
    change e (Fin.snoc p (e.symm (Fin.snoc (base p) j) (Fin.last n))) (Fin.last n) = j
    have he : Fin.snoc p (e.symm (Fin.snoc (base p) j) (Fin.last n)) =
        e.symm (Fin.snoc (base p) j) := by
      nth_rw 1 [← k]
      exact Fin.snoc_init_self _
    rw [he,Equiv.apply_symm_apply,Fin.snoc_last]

theorem childrenFiberPerm_snoc {n : ℕ} (e : Word (n+1) ≃ Word (n+1)) (base : Word n ≃ Word n)
    (h : ∀ x, Fin.init (e x) = base (Fin.init x)) (p : Word n) (i : ℕ) :
    e (Fin.snoc p i) = Fin.snoc (base p) (childrenFiberPerm e base h p i) := by
  have e' := h (Fin.snoc p i)
  rw [Fin.init_snoc] at e'
  change e (Fin.snoc p i) = Fin.snoc (base p) (e (Fin.snoc p i) (Fin.last n))
  rw [← e',Fin.snoc_init_self]


theorem ShapeIncidence.parentOf {a : Ordinal.{u}} {r : Rank a} {shape : Shape r}
    {M : Before r → ℕ ≃ ℕ} {x y : shape.Entry} {i j : ℕ}
    (h : ShapeIncidence shape M x y i j) (p : ParentSpec r)
    (hp : parentSpec shape = some p) : p.parent j = M p.rank (p.parent i) := by
  cases shape with
  | base => cases hp
  | limit => cases hp
  | successor q e parent =>
    cases parent with
    | none => cases hp
    | some p' =>
      have he : p' = p := Option.some.inj hp
      subst p'
      exact h.2

abbrev ladderRank {L : LadderSystem.{u}} {a : Ordinal.{u}} (s : Rank a)
    (hs : IsSuccLimit s.1) (n : ℕ) := (scheduleLadder L s hs n).1

theorem ladderRank_previous {L : LadderSystem.{u}} {a : Ordinal.{u}} (s : Rank a)
    (hs : IsSuccLimit s.1) (n : ℕ) :
    (ladderRank (L:=L) s hs n).1 < (ladderRank (L:=L) s hs (n+1)).1 :=
  L.increasing s.1 hs (Nat.lt_succ_self n)

def matchedWord {L : LadderSystem.{u}} {a b : Ordinal.{u}} {S : PrintedSchedule L a}
    {x y : Diagram (printedDiagramSpec S)}
    (M : PrefixMatching (printedDiagramSpec S) b x y) (s : Rank a)
    (hs : IsSuccLimit s.1) (n : ℕ) (h : (ladderRank (L:=L) s hs n).1 < b) :
    Word (n+1) ≃ Word (n+1) :=
  (S.words s n).trans ((M.perm (ladderRank (L:=L) s hs n) h).trans (S.words s n).symm)

theorem matchedWord_init {L : LadderSystem.{u}} {a b : Ordinal.{u}} {S : PrintedSchedule L a}
    {x y : Diagram (printedDiagramSpec S)}
    (M : PrefixMatching (printedDiagramSpec S) b x y) (s : Rank a)
    (hs : IsSuccLimit s.1) (n : ℕ) (h : (ladderRank (L:=L) s hs (n+1)).1 < b)
    (w : Word ((n+1)+1)) :
    Fin.init (matchedWord M s hs (n+1) h w) =
      matchedWord M s hs n ((ladderRank_previous (L:=L) s hs n).trans h) (Fin.init w) := by
  obtain ⟨he,hne⟩ := scheduleNode_limitLater S s hs n
  let r := ladderRank (L:=L) s hs (n+1)
  let p : ParentSpec r :=
    ⟨⟨ladderRank (L:=L) s hs n,he⟩,fun i => S.words s n (Fin.init ((S.words s (n+1)).symm i))⟩
  have hp : parentSpec ((printedDiagramSpec S).shape r) = some p := by
    rw [(printedDiagramAddressData S).nodeParent]
    change (scheduleNode S r).parent = _
    rw [hne]
    rfl
  have hh := (M.incidence r h (S.words s (n+1) w)).parentOf p hp
  apply (S.words s n).injective
  change S.words s n (Fin.init ((S.words s (n+1)).symm
    (M.perm r h (S.words s (n+1) w)))) =
    S.words s n ((S.words s n).symm (M.perm _ _ (S.words s n (Fin.init w))))
  rw [Equiv.apply_symm_apply]
  dsimp [p] at hh
  rwa [Equiv.symm_apply_apply] at hh

def oldParentWord {L : LadderSystem.{u}} {a b : Ordinal.{u}} {S : PrintedSchedule L a}
    {x y : Diagram (printedDiagramSpec S)}
    (M : PrefixMatching (printedDiagramSpec S) b x y) (s : Rank a)
    (hs : IsSuccLimit s.1) :
    (n : ℕ) → (h : (ladderRank (L:=L) s hs n).1 < b) → Word n ≃ Word n
  | 0, _ => Equiv.refl _
  | n+1, h => matchedWord M s hs n ((ladderRank_previous (L:=L) s hs n).trans h)

theorem oldParentWord_init {L : LadderSystem.{u}} {a b : Ordinal.{u}}
    {S : PrintedSchedule L a} {x y : Diagram (printedDiagramSpec S)}
    (M : PrefixMatching (printedDiagramSpec S) b x y) (s : Rank a) (hs : IsSuccLimit s.1)
    (n) (h : (ladderRank (L:=L) s hs n).1 < b) (w : Word (n+1)) :
    Fin.init (matchedWord M s hs n h w) = oldParentWord M s hs n h (Fin.init w) := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n => exact matchedWord_init M s hs n h w

def prefixChildPerm {L : LadderSystem.{u}} {a b : Ordinal.{u}} {S : PrintedSchedule L a}
    {x y : Diagram (printedDiagramSpec S)}
    (M : PrefixMatching (printedDiagramSpec S) b x y) (s : Rank a)
    (hs : IsSuccLimit s.1) (n : ℕ) (w : Word n) : ℕ ≃ ℕ :=
  if h : (ladderRank (L:=L) s hs n).1 < b then
    childrenFiberPerm (matchedWord M s hs n h) (oldParentWord M s hs n h)
      (oldParentWord_init M s hs n h) w
  else Equiv.refl _

theorem wordWarp_matches {L : LadderSystem.{u}} {a b : Ordinal.{u}}
    {S : PrintedSchedule L a} {x y : Diagram (printedDiagramSpec S)}
    (M : PrefixMatching (printedDiagramSpec S) b x y) (s : Rank a) (hs : IsSuccLimit s.1)
    (n : ℕ) (h : (ladderRank (L:=L) s hs n).1 < b) :
    wordWarp (prefixChildPerm M s hs) (n+1) = matchedWord M s hs n h := by
  have main (n : ℕ) (h : (ladderRank (L:=L) s hs n).1 < b)
      (hb : wordWarp (prefixChildPerm M s hs) n = oldParentWord M s hs n h) :
      wordWarp (prefixChildPerm M s hs) (n+1) = matchedWord M s hs n h := by
    ext w i
    have he : wordWarp (prefixChildPerm M s hs) (n+1) w = matchedWord M s hs n h w := by
      rw [← Fin.snoc_init_self w]
      rw [wordWarp_snoc,hb,prefixChildPerm,dite_eq_left h]
      rw [childrenFiberPerm_snoc (matchedWord M s hs n h) (oldParentWord M s hs n h)
        (oldParentWord_init M s hs n h)]
    exact congrFun he i
  induction n with
  | zero => exact main 0 h rfl
  | succ n ih => exact main (n+1) h (ih ((ladderRank_previous (L:=L) s hs n).trans h))


def ladderWarpIndex {L : LadderSystem.{u}} {a b : Ordinal.{u}} {S : PrintedSchedule L a}
    {x y : Diagram (printedDiagramSpec S)}
    (M : PrefixMatching (printedDiagramSpec S) b x y) (s : Rank a)
    (hs : IsSuccLimit s.1) (n : ℕ) : ℕ ≃ ℕ :=
  (S.words s n).symm.trans
    ((wordWarp (prefixChildPerm M s hs) (n+1)).trans (S.words s n))

def printedWarpIndex {L : LadderSystem.{u}} {a b : Ordinal.{u}} {S : PrintedSchedule L a}
    {x y : Diagram (printedDiagramSpec S)}
    (M : PrefixMatching (printedDiagramSpec S) b x y) (r : Rank a) : ℕ ≃ ℕ := by
  classical
  exact if h : Nonempty (Occurrence L r) then
    let o := Classical.choice h
    ladderWarpIndex M o.limit o.isLimit o.index
  else if hr : r.1 < b then M.perm r hr else Equiv.refl _

theorem printedWarpIndex_occurrence {L : LadderSystem.{u}} {a b : Ordinal.{u}}
    {S : PrintedSchedule L a} {x y : Diagram (printedDiagramSpec S)}
    (M : PrefixMatching (printedDiagramSpec S) b x y) {r : Rank a} (o : Occurrence L r) :
    printedWarpIndex M r = ladderWarpIndex M o.limit o.isLimit o.index := by
  have h : Nonempty (Occurrence L r) := ⟨o⟩
  rw [printedWarpIndex,dite_eq_left h]
  obtain he : Classical.choice h = o := (S.occurrenceSubsingleton r).elim _ _
  rw [he]

theorem printedWarpIndex_ladder {L : LadderSystem.{u}} {a b : Ordinal.{u}}
    {S : PrintedSchedule L a} {x y : Diagram (printedDiagramSpec S)}
    (M : PrefixMatching (printedDiagramSpec S) b x y) (s : Rank a) (hs : IsSuccLimit s.1)
    (n : ℕ) : printedWarpIndex M (ladderRank (L:=L) s hs n) = ladderWarpIndex M s hs n :=
  printedWarpIndex_occurrence M (⟨s,hs,n,rfl⟩ : Occurrence L (ladderRank (L:=L) s hs n))

theorem printedWarpIndex_extends {L : LadderSystem.{u}} {a b : Ordinal.{u}}
    {S : PrintedSchedule L a} {x y : Diagram (printedDiagramSpec S)}
    (M : PrefixMatching (printedDiagramSpec S) b x y) (r : Rank a) (hr : r.1 < b) :
    printedWarpIndex M r = M.perm r hr := by
  by_cases h : Nonempty (Occurrence L r)
  · obtain ⟨⟨s,hs,n,hn⟩⟩ := h
    have e : ladderRank (L:=L) s hs n = r := Subtype.ext hn
    subst r
    rw [printedWarpIndex_ladder,ladderWarpIndex,wordWarp_matches M s hs n hr]
    ext i
    simp [matchedWord]
  · rw [printedWarpIndex,dite_eq_right h,dite_eq_left hr]

theorem printedWarpIndex_parent {L : LadderSystem.{u}} {a b : Ordinal.{u}}
    {S : PrintedSchedule L a} {x y : Diagram (printedDiagramSpec S)}
    (M : PrefixMatching (printedDiagramSpec S) b x y) (r : Rank a) (p : ParentSpec r)
    (hp : parentSpec ((printedDiagramSpec S).shape r) = some p) (i : ℕ) :
    p.parent (printedWarpIndex M r i) = printedWarpIndex M p.rank.1 (p.parent i) := by
  rw [(printedDiagramAddressData S).nodeParent] at hp
  change (scheduleNode S r).parent = _ at hp
  by_cases h : Nonempty (Occurrence L r)
  · obtain ⟨⟨s,hs,n,hn⟩⟩ := h
    have e : ladderRank (L:=L) s hs n = r := Subtype.ext hn
    subst r
    cases n with
    | zero => rw [scheduleNode_limitZero S s hs] at hp; cases hp
    | succ n =>
      obtain ⟨he,hne⟩ := scheduleNode_limitLater S s hs n
      rw [hne] at hp
      let p' : ParentSpec (ladderRank (L:=L) s hs (n+1)) :=
        ⟨⟨ladderRank (L:=L) s hs n,he⟩,fun i =>
          S.words s n (Fin.init ((S.words s (n+1)).symm i))⟩
      change some p' = some p at hp
      have hpp : p = p' := (Option.some.inj hp).symm
      rw [hpp,printedWarpIndex_ladder]
      change S.words s n (Fin.init ((S.words s (n+1)).symm
        (ladderWarpIndex M s hs (n+1) i))) =
        printedWarpIndex M (ladderRank (L:=L) s hs n)
          (S.words s n (Fin.init ((S.words s (n+1)).symm i)))
      rw [printedWarpIndex_ladder]
      simp only [ladderWarpIndex,Equiv.trans_apply,Equiv.symm_apply_apply,wordWarp_init]
  · have hne : scheduleNode S r = .plain := dite_eq_right h
    rw [hne] at hp
    cases hp

def printedWarpPath {L : LadderSystem.{u}} {a b : Ordinal.{u}}
    {S : PrintedSchedule L a} {x y : Diagram (printedDiagramSpec S)}
    (M : PrefixMatching (printedDiagramSpec S) b x y) (s : Rank a) (hs : IsSuccLimit s.1) :
    (ℕ → ℕ) ≃ₜ (ℕ → ℕ) :=
  pathWarpHomeomorph (prefixChildPerm M s hs)

theorem printedWarpIndex_path {L : LadderSystem.{u}} {a b : Ordinal.{u}}
    {S : PrintedSchedule L a} {x y : Diagram (printedDiagramSpec S)}
    (M : PrefixMatching (printedDiagramSpec S) b x y) (s : Rank a)
    (hs : IsSuccLimit s.1) (ladder : ℕ → Before s) (code : ∀ n, Word (n+1) ≃ ℕ)
    (he : (printedDiagramSpec S).shape s = .limit hs ladder code)
    (z : ℕ → ℕ) (n : ℕ) :
    prefixRead n (code n) (printedWarpPath M s hs z) =
      printedWarpIndex M (ladder n).1 (prefixRead n (code n) z) := by
  have hc : Shape.limit hs (scheduleLadder L s hs) (S.words s) = Shape.limit hs ladder code :=
    (scheduleShape_limit S s hs).symm.trans he
  cases hc
  rw [printedWarpIndex_ladder]
  change S.words s n (pathPrefix (n+1) (pathWarp (prefixChildPerm M s hs) z)) =
    (ladderWarpIndex M s hs n) (S.words s n (pathPrefix (n+1) z))
  simp only [pathWarp_prefix,ladderWarpIndex,Equiv.trans_apply,Equiv.symm_apply_apply]

/-- On the literal addressed diagram, the unique permutation of two
injective prefixes extends to an actual reindexing of all raw data.
This uses no uniform selection of the reindexing in the prefixes. -/
def printedPrefixReindexing {L : LadderSystem.{u}} {a b : Ordinal.{u}}
    {S : PrintedSchedule L a} {x y : Diagram (printedDiagramSpec S)}
    (M : PrefixMatching (printedDiagramSpec S) b x y) : RawReindexing (printedDiagramSpec S) where
  perm := printedWarpIndex M
  paths := fun r hl _ _ _ => printedWarpPath M r hl
  parent := printedWarpIndex_parent M
  path := printedWarpIndex_path M

theorem printedPrefixReindexing_extends {L : LadderSystem.{u}} {a b : Ordinal.{u}}
    {S : PrintedSchedule L a} {x y : Diagram (printedDiagramSpec S)}
    (M : PrefixMatching (printedDiagramSpec S) b x y) :
    ∀ r hr, (printedPrefixReindexing M).perm r = M.perm r hr :=
  printedWarpIndex_extends M

/-- The printed injective-prefix extension: related prefixes have
homeomorphic raw completion spaces. Each completion is matched to a
top-equivalent completion, and all prefix equivalences are reflected. -/
theorem printedInjectivePrefixTailHomeomorphism {L : LadderSystem.{u}} {a b : Ordinal.{u}}
    (hc : Countable (Iio a)) (S : PrintedSchedule L a) (x y : Diagram (printedDiagramSpec S))
    (hx : injectivePrefixValues (printedDiagramSpec S) b x)
    (hy : injectivePrefixValues (printedDiagramSpec S) b y)
    (hxy : Prefix (printedDiagramSpec S) b x y) :
    ∃ H : RawTail (printedDiagramSpec S) b x ≃ₜ RawTail (printedDiagramSpec S) b y,
      (∀ u, Prefix (printedDiagramSpec S) a u.1 (H u).1) ∧
      (∀ s u v, Prefix (printedDiagramSpec S) s u.1 v.1 ↔
        Prefix (printedDiagramSpec S) s (H u).1 (H v).1) := by
  let M := injectivePrefixMatching L hc (printedDiagramSpec S) b x y hx hy hxy
  let F := printedPrefixReindexing M
  have hF := printedPrefixReindexing_extends M
  refine ⟨F.tailHomeomorph M hF, ?_, ?_⟩
  · intro u
    exact F.prefixRelated u.1 a
  · intro s u v
    exact F.tailHomeomorph_preserves M hF L hc s u v


open Filter Topology

/-- The literal dense G-delta carrier of distinct payloads, rows and paths. -/
def printedGenericDiagrams {a : Ordinal.{u}} (D : DiagramSpec a) : Set (Diagram D) :=
  {x | ∀ r : Rank a, Injective (x r)}

theorem shapeEntryPolish {a : Ordinal.{u}} {r : Rank a} (s : Shape r) : PolishSpace s.Entry := by
  have hBool : PolishSpace Bool := by
    let f : Bool → ℕ := fun x => if x then 1 else 0
    have hf : Continuous f := continuous_of_discreteTopology
    have hinj : Injective f := by intro i j h; cases i <;> cases j <;> simp_all [f]
    exact (hf.isClosedEmbedding hinj).polishSpace
  cases s
  · exact inferInstanceAs (PolishSpace (ℕ → Bool))
  · exact inferInstanceAs (PolishSpace (ℕ → Bool))
  · exact inferInstanceAs (PolishSpace (ℕ → ℕ))

theorem diagramPolish {a : Ordinal.{u}} (D : DiagramSpec a) [Countable (Rank a)] :
    PolishSpace (Diagram D) := by
  have (r : Rank a) : PolishSpace (D.shape r).Entry := shapeEntryPolish (D.shape r)
  exact inferInstanceAs (PolishSpace (∀ r : Rank a, ℕ → (D.shape r).Entry))

theorem printedGenericDiagrams_isGdelta {a : Ordinal.{u}} (D : DiagramSpec a)
    [Countable (Rank a)] : IsGδ (printedGenericDiagrams D) := by
  let K (r : Rank a) (i j : ℕ) := {x : Diagram D | i ≠ j → x r i ≠ x r j}
  have hK (r : Rank a) (i j : ℕ) : IsOpen (K r i j) := by
    by_cases he : i = j
    · have e : K r i j = univ := by ext x; simp [K,he]
      rw [e]
      exact isOpen_univ
    · have e : K r i j = {x | x r i ≠ x r j} := by ext x; simp [K,he]
      rw [e]
      exact (isClosed_eq ((continuous_apply i).comp (continuous_apply r))
        ((continuous_apply j).comp (continuous_apply r))).isOpen_compl
  have h : printedGenericDiagrams D = ⋂ r, ⋂ i, ⋂ j, K r i j := by
    ext x
    simp only [printedGenericDiagrams,mem_ofPred_eq,mem_iInter,K]
    exact forall_congr' fun r => ⟨fun hx i j hij e => hij (hx e),
      fun hx i j e => by_contra fun he => hx i j he e⟩
  rw [h]
  exact IsGδ.iInter fun r => IsGδ.iInter fun i => IsGδ.iInter fun j => (hK r i j).isGδ

theorem printedGenericDiagrams_dense {a : Ordinal.{u}} (D : DiagramSpec a)
    [Countable (Rank a)] : Dense (printedGenericDiagrams D) := by
  have := diagramPolish D
  exact dense_of_mem_residual (genericDistinctEntries id D.shape)

theorem printedGenericDiagrams_injective {a : Ordinal.{u}} (D : DiagramSpec a)
    (b : Ordinal.{u}) {x : Diagram D} (hx : x ∈ printedGenericDiagrams D) :
    injectivePrefixValues D b x := vertexInjective_of_distinctRawPrefix D x (fun r _ => hx r)

/-- Lines 69–79 before the simultaneous canonization theorem, without a
hypothesis of injective value readings in the separate tail assertion. -/
theorem printedGenericTails {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (hc : Countable (Iio a)) (S : PrintedSchedule L a) :
    Dense (printedGenericDiagrams (printedDiagramSpec S)) ∧
    IsGδ (printedGenericDiagrams (printedDiagramSpec S)) ∧
    ∀ b x y, x ∈ printedGenericDiagrams (printedDiagramSpec S) →
      y ∈ printedGenericDiagrams (printedDiagramSpec S) → Prefix (printedDiagramSpec S) b x y →
      ∃ H : RawTail (printedDiagramSpec S) b x ≃ₜ RawTail (printedDiagramSpec S) b y,
        (∀ u, Prefix (printedDiagramSpec S) a u.1 (H u).1) ∧
        (∀ s u v, Prefix (printedDiagramSpec S) s u.1 v.1 ↔
          Prefix (printedDiagramSpec S) s (H u).1 (H v).1) := by
  have : Countable (Rank a) := hc
  refine ⟨printedGenericDiagrams_dense _,printedGenericDiagrams_isGdelta _,?_⟩
  intro b x y hx hy h
  exact printedInjectivePrefixTailHomeomorphism hc S x y
    (printedGenericDiagrams_injective _ b hx) (printedGenericDiagrams_injective _ b hy) h

end
end InvariantsUniversality.Chapter4.Interval
