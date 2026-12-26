import IUCore

/-!
## Ground transport of random names

The tag transformation is applied hereditarily to every pair of every name.
The argument about extensions uses the literal evaluation relation at both filters.
-/

noncomputable section

open ZFSet IUActualGroundForcing

namespace IU1082

universe u

section Transport

variable {M : ZFSet.{u}} (P : InternalForcing M)

/-- Ground graph of a condition map. -/
def tagGraph (e : P.Conditions → P.Conditions) : ZFSet.{u} :=
  ZFSet.range fun p : P.Conditions => pair p.val (e p).val

/-- Recursively substitute the new condition at every node. -/
def moveName (e : P.Conditions → P.Conditions) (τ : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun a : Entries P Set.univ τ =>
    pair (moveName e a.val.1.val) (e a.val.2).val
termination_by τ.rank
decreasing_by exact child_rank a.property.1

/-- A ground recursion graph on a domain closed under child names. The parameter
`E` is a relation on tags. These clauses speak only of pairs and membership. -/
structure TagRecursion (E X F : ZFSet.{u}) : Prop where
  child : ∀ τ ∈ X, ∀ (σ : ZFSet.{u}) (p : P.Conditions), pair σ p.val ∈ τ → σ ∈ X
  total : ∀ τ ∈ X, ∃ ρ, pair τ ρ ∈ F
  step : ∀ τ ∈ X, ∀ ρ, pair τ ρ ∈ F → ∀ z, z ∈ ρ ↔
    ∃ (σ : ZFSet.{u}) (p : P.Conditions) (ν q : ZFSet.{u}),
      pair σ p.val ∈ τ ∧ pair σ ν ∈ F ∧ pair p.val q ∈ E ∧ z = pair ν q

/-- Ground well-founded recursion on the transitive closure of one parameter.
No valuation, generic filter, or external transformation occurs in this premise. -/
def MoveClosure : Prop :=
  ∀ E ∈ M, ∀ τ ∈ M, ∃ X ∈ M, ∃ F ∈ M, τ ∈ X ∧ TagRecursion P E X F

variable (e : P.Conditions → P.Conditions)

theorem mem_moveName (τ z : ZFSet.{u}) :
    z ∈ moveName P e τ ↔ ∃ (σ : ZFSet.{u}) (p : P.Conditions),
      pair σ p.val ∈ τ ∧ z = pair (moveName P e σ) (e p).val := by
  rw [moveName, ZFSet.mem_range]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨_, _, a.property.1, ha.symm⟩
  · rintro ⟨σ, p, h, rfl⟩
    exact ⟨⟨(⟨σ, child_bound h⟩, p), h, Set.mem_univ p⟩, rfl⟩

theorem tagGraph_iff (p : P.Conditions) (q : ZFSet.{u}) :
    pair p.val q ∈ tagGraph P e ↔ q = (e p).val := by
  constructor
  · intro h
    obtain ⟨p', hp⟩ := ZFSet.mem_range.1 h
    obtain ⟨h₁, h₂⟩ := ZFSet.pair_injective hp
    have hpp : p' = p := Subtype.ext h₁
    exact h₂.symm.trans (congrArg (fun t => (e t).val) hpp)
  · rintro rfl
    exact ZFSet.mem_range.2 ⟨p, rfl⟩

/-- Absoluteness of the graph equation, by rank induction in the ambient universe. -/
theorem moveName_eq {X F : ZFSet.{u}} (T : TagRecursion P (tagGraph P e) X F)
    (τ ρ : ZFSet.{u}) (hτ : τ ∈ X) (hρ : pair τ ρ ∈ F) : ρ = moveName P e τ := by
  apply ZFSet.ext
  intro z
  rw [T.step τ hτ ρ hρ z, mem_moveName]
  constructor
  · rintro ⟨σ, p, ν, q, hσ, hν, hq, rfl⟩
    refine ⟨σ, p, hσ, ?_⟩
    exact congrArg₂ pair (moveName_eq T σ ν (T.child τ hτ σ p hσ) hν)
      ((tagGraph_iff P e p q).1 hq)
  · rintro ⟨σ, p, hσ, rfl⟩
    have hX := T.child τ hτ σ p hσ
    obtain ⟨ν, hν⟩ := T.total σ hX
    exact ⟨σ, p, ν, (e p).val, hσ, hν, (tagGraph_iff P e p _).2 rfl,
      congrArg (fun a => pair a (e p).val) (moveName_eq T σ ν hX hν).symm⟩
termination_by τ.rank
decreasing_by all_goals exact child_rank hσ

theorem moveName_mem (C : MoveClosure P) (he : tagGraph P e ∈ M) {τ} (hτ : τ ∈ M) :
    moveName P e τ ∈ M := by
  obtain ⟨X, _, F, hF, hx, T⟩ := C _ he τ hτ
  obtain ⟨ρ, hρ⟩ := T.total τ hx
  rw [← moveName_eq P e T τ ρ hx hρ]
  have hp := P.down (P.down hF hρ) (ZFSet.mem_pair.2 (.inr rfl))
  exact P.down hp (ZFSet.mem_pair.2 (.inr rfl))

theorem moveName_hereditary (τ : ZFSet.{u}) :
    HereditaryName P (moveName P e τ) := by
  rw [HereditaryName]
  intro z hz
  obtain ⟨σ, p, h, rfl⟩ := (mem_moveName P e τ z).1 hz
  exact ⟨moveName P e σ, e p, (mem_moveName P e τ _).2 ⟨σ, p, h, rfl⟩,
    rfl, moveName_hereditary σ⟩
termination_by τ.rank
decreasing_by exact child_rank h

variable {G H : Set P.Conditions}

/-- Evaluation commutes with the substitution whenever the two filters
correspond on the tagged conditions. -/
theorem val_moveName (h : ∀ p, p ∈ G ↔ e p ∈ H) (τ : ZFSet.{u}) :
    val P H (moveName P e τ) = val P G τ := by
  apply ZFSet.ext
  intro z
  rw [mem_val, mem_val]
  constructor
  · rintro ⟨ρ, q, hρ, hq, rfl⟩
    obtain ⟨σ, p, hσ, he⟩ := (mem_moveName P e τ _).1 hρ
    obtain ⟨rfl, hp⟩ := ZFSet.pair_injective he
    have hqe : q = e p := Subtype.ext hp
    exact ⟨σ, p, hσ, (h p).2 (hqe ▸ hq), val_moveName h σ⟩
  · rintro ⟨σ, p, hσ, hp, rfl⟩
    exact ⟨moveName P e σ, e p, (mem_moveName P e τ _).2 ⟨σ, p, hσ, rfl⟩,
      (h p).1 hp, (val_moveName h σ).symm⟩
termination_by τ.rank
decreasing_by all_goals exact child_rank hσ

theorem extension_subset_move (C : MoveClosure P) (he : tagGraph P e ∈ M)
    (h : ∀ p, p ∈ G ↔ e p ∈ H) : extension P G ⊆ extension P H := by
  intro z hz
  obtain ⟨⟨⟨τ, hτ⟩, _⟩, rfl⟩ := ZFSet.mem_range.1 hz
  exact ZFSet.mem_range.2
    ⟨⟨⟨_, moveName_mem P e C he hτ⟩, moveName_hereditary P e τ⟩, val_moveName P e h τ⟩

end Transport

open MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)

/-- A coordinatewise syntactic substitution in the ground Borel language. -/
def Code.pullBit (s : ℕ → Code) : Code → Code
  | .bit n => s n
  | .neg a => .neg (a.pullBit s)
  | .join a => .join (fun i => (a i).pullBit s)

/-- This identity holds at every input, including non-random inputs. -/
theorem Code.denote_pullBit {s : ℕ → Code} {f : Cantor → Cantor}
    (hs : ∀ i x, x ∈ (s i).denote ↔ f x i = true) (c : Code) :
    (c.pullBit s).denote = f ⁻¹' c.denote := by
  induction c with
  | bit n => exact Set.ext fun x => hs n x
  | neg a ih => rw [Code.pullBit, Code.denote, ih, Code.denote, Set.preimage_compl]
  | join a ih =>
    rw [Code.pullBit, Code.denote, Code.denote, Set.preimage_iUnion]
    exact congrArg Set.iUnion (funext ih)

/-- Local equations on the graph of a recursion through raw code trees.
The domain contains the requested inputs and the subtrees visited from them.
There is no interpretation of a code at a real in these equations. -/
structure SyntaxRecursion (S X F : ZFSet.{0}) : Prop where
  total : ∀ x ∈ X, ∃ y, pair x y ∈ F
  atom : ∀ n y, pair (nat n) y ∈ F → pair (nat n) y ∈ S
  neg : ∀ t y, pair (pair (nat 0) t) y ∈ F →
    ∃ z, pair t z ∈ F ∧ y = pair (nat 0) z
  join : ∀ g y, pair (pair (nat 1) g) y ∈ F →
    ∃ u : ℕ → ZFSet.{0}, (∀ n, ∃ t, pair (nat n) t ∈ g ∧ pair t (u n) ∈ F) ∧
      y = pair (nat 1) (graph u)

/-- Output agreement follows from just the raw graph equations. -/
theorem SyntaxRecursion.exact {s : ℕ → Code} {X F : ZFSet.{0}}
    (T : SyntaxRecursion (graph fun n => (s n).raw) X F)
    (c : Code) (y : ZFSet.{0}) (h : pair c.raw y ∈ F) : y = (c.pullBit s).raw := by
  induction c generalizing y with
  | bit n => exact ((mem_graph _ _ _).mp (T.atom n y h)).symm
  | neg a ih =>
    obtain ⟨z, hz, rfl⟩ := T.neg a.raw y h
    rw [Code.pullBit, Code.raw, ih _ hz]
  | join a ih =>
    obtain ⟨u, hu, rfl⟩ := T.join (graph fun n => (a n).raw) y h
    have he : u = fun n => ((a n).pullBit s).raw := by
      funext n
      obtain ⟨t, ht, htn⟩ := hu n
      exact ih n _ ((mem_graph _ _ _).mp ht ▸ htn)
    rw [Code.pullBit, Code.raw, he]

/-- Two finite instances of ground well-founded recursion and one elementary
separation. Both recursion graphs have ground parameters. -/
structure PullbackClosure (M : ZFSet.{0}) : Prop where
  syntaxGraph : ∀ s : ℕ → Code, graph (fun i => (s i).raw) ∈ M →
    ∀ X ∈ M, (∀ x ∈ X, ∃ c : Code, c.raw = x) →
      ∃ F ∈ M, SyntaxRecursion (graph fun n => (s n).raw) X F
  restrict : ∀ X ∈ M, ∀ F ∈ M, ZFSet.sep (fun z => ∃ x ∈ X, ∃ y, z = pair x y) F ∈ M
  move : ∀ P : InternalForcing M, MoveClosure P

variable {M : ZFSet.{0}}

/-- A real transformation with a concrete ground code for every output coordinate. -/
def CodedBits (M : ZFSet.{0}) (f : Cantor → Cantor) : Prop :=
  ∃ s : ℕ → Code, graph (fun i => (s i).raw) ∈ M ∧
    ∀ i x, x ∈ (s i).denote ↔ f x i = true

/-- Both directions of the homeomorphism carry certificates in the same model. -/
structure GroundHomeo (M : ZFSet.{0}) where
  homeo : Cantor ≃ₜ Cantor
  coded : CodedBits M homeo
  inverse : CodedBits M homeo.symm
  fair : MeasurePreserving homeo fairHaar fairHaar
  fair_symm : MeasurePreserving homeo.symm fairHaar fairHaar

namespace PullbackClosure

variable (h : PullbackClosure M) (A : RandomModel M)

include h in
theorem substitute (s : ℕ → Code) (hs : graph (fun i => (s i).raw) ∈ M)
    (X : ZFSet.{0}) (hX : X ∈ M) (a : ↥X → Code) (ha : ∀ i, (a i).raw = i.val) :
    ZFSet.range (fun i => pair i.val ((a i).pullBit s).raw) ∈ M := by
  obtain ⟨F, hF, T⟩ := h.syntaxGraph s hs X hX (fun x hx => ⟨a ⟨x, hx⟩, ha _⟩)
  have he : ZFSet.range (fun i => pair i.val ((a i).pullBit s).raw) =
      ZFSet.sep (fun z => ∃ x ∈ X, ∃ y, z = pair x y) F := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_range, ZFSet.mem_sep]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨y, hy⟩ := T.total i.val i.property
      have ht := T.exact (a i) y (by rwa [ha])
      exact ⟨ht ▸ hy, _, i.property, _, rfl⟩
    · rintro ⟨hz, x, hx, y, rfl⟩
      let i : ↥X := ⟨x, hx⟩
      have ht := T.exact (a i) y (by rw [ha]; exact hz)
      exact ⟨i, congrArg (pair x) ht.symm⟩
  rw [he]
  exact h.restrict X hX F hF

include h A in
theorem code_pull {s : ℕ → Code} (hs : graph (fun i => (s i).raw) ∈ M)
    {c : Code} (hc : c.raw ∈ M) : (c.pullBit s).raw ∈ M := by
  let X : ZFSet.{0} := {c.raw}
  obtain ⟨F, hF, T⟩ := h.syntaxGraph s hs X (A.base.singleton hc)
    (fun _ hx => ⟨c, (ZFSet.mem_singleton.1 hx).symm⟩)
  obtain ⟨y, hy⟩ := T.total _ (ZFSet.mem_singleton.2 rfl)
  rw [← T.exact c y hy]
  have hp := A.P.down (A.P.down hF hy) (ZFSet.mem_pair.2 (.inr rfl))
  exact A.P.down hp (ZFSet.mem_pair.2 (.inr rfl))

include h A in
theorem random_image {f : Cantor → Cantor} (hf : CodedBits M f)
    (hm : MeasurePreserving f fairHaar fairHaar) {x : Cantor} (hx : x ∈ R M) :
    f x ∈ R M := by
  obtain ⟨s, hs, hbit⟩ := hf
  intro c hc hc0
  have hnull := hm.preimage_null hc0
  rw [← Code.denote_pullBit hbit] at hnull
  have hn := hx (c.pullBit s) (h.code_pull A hs hc) hnull
  rwa [Code.denote_pullBit hbit] at hn

include h in
/-- Syntactic preimages give a condition map with a literal graph in the
ground and an exact filter law. There is no exceptional set of inputs. -/
theorem condition_pull {f : Cantor → Cantor} (hf : CodedBits M f)
    (hm : MeasurePreserving f fairHaar fairHaar) :
    ∃ e : A.P.Conditions → A.P.Conditions, tagGraph A.P e ∈ M ∧
      (∀ p, (A.rep (e p)).denote = f ⁻¹' (A.rep p).denote) ∧
      (∀ p q, A.P.le (e p) (e q) ↔ A.P.le p q) ∧
      (∀ x p, p ∈ A.G (f x) ↔ e p ∈ A.G x) := by
  obtain ⟨s, hs, hbit⟩ := hf
  have hone (p : A.P.Conditions) : ∃ q, A.rep q = (A.rep p).pullBit s := by
    apply A.all _ (h.code_pull A hs (A.ground p))
    rw [Code.denote_pullBit hbit, hm.measure_preimage (A.rep p).measurable.nullMeasurableSet]
    exact A.pos p
  choose e he using hone
  have hden (p : A.P.Conditions) : (A.rep (e p)).denote = f ⁻¹' (A.rep p).denote :=
    (congrArg Code.denote (he p)).trans (Code.denote_pullBit hbit _)
  refine ⟨e, ?_, hden, ?_, ?_⟩
  · have hg := h.substitute s hs A.P.carrier A.P.carrier_mem A.rep A.raw
    have hg' : tagGraph A.P e = ZFSet.range
        (fun p : A.P.Conditions => pair p.val ((A.rep p).pullBit s).raw) := by
      unfold tagGraph
      apply congrArg ZFSet.range
      funext p
      rw [← he p, A.raw]
    exact hg'.symm ▸ hg
  · intro p q
    rw [A.order, A.order, hden, hden, ← Set.preimage_sdiff,
      hm.measure_preimage ((A.rep p).measurable.diff (A.rep q).measurable).nullMeasurableSet]
  · intro x p
    change f x ∈ (A.rep p).denote ↔ x ∈ (A.rep (e p)).denote
    exact (congrArg (fun X : Set Cantor => x ∈ X) (hden p)).symm.to_iff

include h in
theorem subextension {f : Cantor → Cantor} (hf : CodedBits M f)
    (hm : MeasurePreserving f fairHaar fairHaar) (x : Cantor) :
    A.ext (f x) ⊆ A.ext x := by
  obtain ⟨e, he, _, _, hfilter⟩ := h.condition_pull A hf hm
  exact extension_subset_move A.P e (h.move A.P) he (hfilter x)

include h in
theorem same_extension (u : GroundHomeo M) (x : Cantor) :
    A.ext x = A.ext (u.homeo x) := by
  have hf := h.subextension A u.coded u.fair x
  have hg := h.subextension A u.inverse u.fair_symm (u.homeo x)
  rw [u.homeo.symm_apply_apply] at hg
  exact ZFSet.ext fun _ => ⟨fun hx => hg hx, fun hx => hf hx⟩

include h A in
theorem random_iff (u : GroundHomeo M) (x : Cantor) :
    u.homeo x ∈ R M ↔ x ∈ R M := by
  refine ⟨fun hx => ?_, h.random_image A u.coded u.fair⟩
  have hy := h.random_image A u.inverse u.fair_symm hx
  rwa [u.homeo.symm_apply_apply] at hy

include h in
theorem invariant (u : GroundHomeo M) {x : Cantor} (hx : x ∈ R M) :
    u.homeo x ∈ R M ∧ A.ext x = A.ext (u.homeo x) :=
  ⟨(h.random_iff A u x).2 hx, h.same_extension A u x⟩

end PullbackClosure

end IU1082
