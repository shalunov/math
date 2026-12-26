import IUPullback
import IUFragment

/-!
## Moving names for arbitrary ground relations on conditions

The recursive graph is closed under ordinary set membership.  A tag child
is reached in three membership steps through its Kuratowski pair.  This
lets Replacement act directly on the elements of a set.  Separation for
the output at one node uses a product of two double unions as its bound.
-/

set_option autoImplicit false
noncomputable section

namespace IU1082.Conventional

open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

namespace MoveSchema

def output (c r f x z : Tm) : Fm :=
  E fun y => Eb c fun p => E fun w => E fun q =>
    both (member (pack y p) x) (both (member (pack y w) f)
      (both (member (pack p q) r) (equal z (pack w q))))

def valid (c r f : Tm) : Fm :=
  Ab f fun e => E fun x => E fun v =>
    both (equal e (pack x v))
      (both (Ab x fun y => E fun w => member (pack y w) f)
        (A fun z => equiv (member z v) (output c r f x z)))

def covering (c r x f : Tm) : Fm :=
  both (valid c r f) (E fun v => member (pack x v) f)

def least (c r x f : Tm) : Fm :=
  both (covering c r x f) (A fun g =>
    implies (covering c r x g) (Ab f fun e => member e g))

def graphReplacement : Formula :=
  (A fun c => A fun r => replaceBy (least c r)) 0

def imageSeparation : Formula :=
  (A fun c => A fun r => A fun f => A fun x => A fun d =>
    separate d (output c r f x)) 0

end MoveSchema

open MoveSchema

def moveSentences : List Formula := [graphReplacement, imageSeparation]

theorem moveClosed (s : Formula) (hs : s ∈ moveSentences) : s.Scoped 0 := by
  simp only [moveSentences, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> decide

namespace MoveSchema

private def Output (M C R F x z : ZFSet.{0}) : Prop :=
  ∃ y ∈ M, ∃ p ∈ C, ∃ w ∈ M, ∃ q ∈ M,
    pair y p ∈ x ∧ pair y w ∈ F ∧ pair p q ∈ R ∧ z = pair w q

private def DefinedAt (M F y : ZFSet.{0}) : Prop := ∃ w ∈ M, pair y w ∈ F

private def Valid (M C R F : ZFSet.{0}) : Prop :=
  ∀ e ∈ F, ∃ x ∈ M, ∃ v ∈ M, e = pair x v ∧
    (∀ y ∈ x, DefinedAt M F y) ∧
    ∀ z ∈ M, z ∈ v ↔ Output M C R F x z

private def Covering (M C R x F : ZFSet.{0}) : Prop :=
  Valid M C R F ∧ DefinedAt M F x

private def Least (M C R x F : ZFSet.{0}) : Prop :=
  Covering M C R x F ∧ ∀ G ∈ M, Covering M C R x G → ∀ e ∈ F, e ∈ G

private theorem descend (U : ZFSet.{0} → Prop) {x y p : ZFSet.{0}}
    (down : ∀ a, U a → ∀ b ∈ a, U b) (d : ∀ b ∈ x, U b) (h : pair y p ∈ x) :
    U y :=
  down {y} (down _ (d _ h) _ (mem_insert _ _)) _ (mem_singleton.mpr rfl)

private theorem snd_bound {a b s : ZFSet.{0}} (h : pair a b ∈ s) :
    b ∈ sUnion (sUnion s) :=
  mem_sUnion.mpr ⟨{a, b}, mem_sUnion.mpr ⟨_, h, mem_pair.mpr (Or.inr rfl)⟩,
    mem_pair.mpr (Or.inr rfl)⟩

variable {M : ZFSet.{0}} (P : InternalForcing M)

private abbrev Branches (R x : ZFSet.{0}) :=
  {a : (↥(sUnion (sUnion x)) × P.Conditions) × ↥(sUnion (sUnion R)) //
    pair a.1.1.val a.1.2.val ∈ x ∧ pair a.1.2.val a.2.val ∈ R}

/-- External value used only to compare overlapping partial graphs.
All matching tags are used, including multiple outputs for one tag. -/
private def relMove (R x : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range fun a : Branches P R x =>
    pair (relMove R a.val.1.1.val) a.val.2.val
termination_by x.rank
decreasing_by exact child_rank a.property.1

private theorem mem_relMove (R x z : ZFSet.{0}) :
    z ∈ relMove P R x ↔ ∃ y, ∃ p ∈ P.carrier, ∃ q,
      pair y p ∈ x ∧ pair p q ∈ R ∧ z = pair (relMove P R y) q := by
  rw [relMove, ZFSet.mem_range]
  constructor
  · rintro ⟨a, h⟩
    exact ⟨_, _, a.val.1.2.property, _, a.property.1, a.property.2, h.symm⟩
  · rintro ⟨y, p, hp, q, hx, hr, rfl⟩
    exact ⟨⟨((⟨y, child_bound hx⟩, ⟨p, hp⟩), ⟨q, snd_bound hr⟩), hx, hr⟩, rfl⟩

variable {R F x v : ZFSet.{0}}

private theorem valid_entry (h : Valid M P.carrier R F) (he : pair x v ∈ F) :
    x ∈ M ∧ v ∈ M ∧ (∀ y ∈ x, DefinedAt M F y) ∧
      ∀ z ∈ M, z ∈ v ↔ Output M P.carrier R F x z := by
  obtain ⟨a, ha, b, hb, eq, hd, hs⟩ := h _ he
  obtain ⟨rfl, rfl⟩ := pair_inj.mp eq
  exact ⟨ha, hb, hd, hs⟩

private theorem value_eq (B : GroundBase M) (hR : R ∈ M) (h : Valid M P.carrier R F)
    {x v : ZFSet.{0}} (he : pair x v ∈ F) : v = relMove P R x := by
  obtain ⟨hx, hv, hd, hs⟩ := valid_entry P h he
  apply ZFSet.ext
  intro z
  rw [mem_relMove]
  constructor
  · intro hz
    obtain ⟨y, _, p, hp, w, _, q, _, hxy, hyw, hpq, rfl⟩ := (hs z (P.down hv hz)).mp hz
    exact ⟨y, p, hp, q, hxy, hpq, congrArg (fun t => pair t q) (value_eq B hR h hyw)⟩
  · rintro ⟨y, p, hp, q, hxy, hpq, rfl⟩
    have down (a) (aF : DefinedAt M F a) : ∀ b ∈ a, DefinedAt M F b := by
      obtain ⟨b, _, hb⟩ := aF
      exact (valid_entry P h hb).2.2.1
    obtain ⟨w, hw, hyw⟩ := descend (DefinedAt M F) down hd hxy
    have hq := P.down (B.sUnion (B.sUnion hR)) (snd_bound hpq)
    rw [← value_eq B hR h hyw]
    exact (hs _ (B.pair hw hq)).mpr ⟨y, P.child_mem hx hxy, p, hp, w, hw, q, hq,
      hxy, hyw, hpq, rfl⟩
termination_by x.rank
decreasing_by all_goals exact child_rank hxy

private def Correct (R F : ZFSet.{0}) : Prop :=
  ∀ e ∈ F, ∃ x ∈ M, relMove P R x ∈ M ∧ e = pair x (relMove P R x) ∧
    ∀ y ∈ x, pair y (relMove P R y) ∈ F

private theorem correct (B : GroundBase M) (hR : R ∈ M) (h : Valid M P.carrier R F) :
    Correct P R F := by
  intro e he
  obtain ⟨a, ha, b, hb, rfl, hd, _⟩ := h e he
  obtain rfl := value_eq P B hR h he
  refine ⟨a, ha, hb, rfl, ?_⟩
  intro y hy
  obtain ⟨w, _, hw⟩ := hd y hy
  rwa [← value_eq P B hR h hw]

private theorem entry (h : Correct P R F) (he : pair x v ∈ F) :
    v = relMove P R x ∧ relMove P R x ∈ M ∧ ∀ y ∈ x, pair y (relMove P R y) ∈ F := by
  obtain ⟨a, _, ha, eq, hd⟩ := h _ he
  obtain ⟨rfl, rfl⟩ := pair_inj.mp eq
  exact ⟨rfl, ha, hd⟩

private theorem output_iff (B : GroundBase M) (hR : R ∈ M) (h : Correct P R F)
    (hx : x ∈ M) (hd : ∀ y ∈ x, pair y (relMove P R y) ∈ F) (z : ZFSet.{0}) :
    z ∈ relMove P R x ↔ Output M P.carrier R F x z := by
  rw [mem_relMove]
  constructor
  · rintro ⟨y, p, hp, q, hxy, hpq, rfl⟩
    have hy := descend (fun a => pair a (relMove P R a) ∈ F)
      (fun _ ha => (entry P h ha).2.2) hd hxy
    exact ⟨y, P.child_mem hx hxy, p, hp, _, (entry P h hy).2.1,
      q, P.down (B.sUnion (B.sUnion hR)) (snd_bound hpq), hxy, hy, hpq, rfl⟩
  · rintro ⟨y, _, p, hp, w, _, q, _, hxy, hyw, hpq, rfl⟩
    exact ⟨y, p, hp, q, hxy, hpq, congrArg (fun t => pair t q) (entry P h hyw).1⟩

private theorem to_valid (B : GroundBase M) (hR : R ∈ M) (h : Correct P R F) :
    Valid M P.carrier R F := by
  intro e he
  obtain ⟨a, ha, hv, rfl, hd⟩ := h e he
  exact ⟨a, ha, _, hv, rfl, fun y hy => ⟨_, (entry P h (hd y hy)).2.1, hd y hy⟩,
    fun z _ => output_iff P B hR h ha hd z⟩

private theorem canonical (B : GroundBase M) (hR : R ∈ M) (h : Covering M P.carrier R x F) :
    pair x (relMove P R x) ∈ F := by
  obtain ⟨v, _, hv⟩ := h.2
  rwa [← value_eq P B hR h.1 hv]

private theorem least_unique {C G : ZFSet.{0}} (hF : F ∈ M) (hG : G ∈ M)
    (f : Least M C R x F) (g : Least M C R x G) : G = F :=
  ZFSet.ext fun e => ⟨g.2 _ hF f.1 e, f.2 _ hG g.1 e⟩

private def ImageSep (M C R : ZFSet.{0}) : Prop :=
  ∀ F ∈ M, ∀ x ∈ M, ∀ d ∈ M, DecisionFormula.Separate M d (Output M C R F x)

private theorem next_mem (B : GroundBase M) (hR : R ∈ M) (sep : ImageSep M P.carrier R)
    (hx : x ∈ M) (hF : F ∈ M) (h : Correct P R F)
    (hd : ∀ y ∈ x, pair y (relMove P R y) ∈ F) : relMove P R x ∈ M := by
  obtain ⟨T, hT, ht⟩ := sep _ hF _ hx _ (B.prod (B.sUnion (B.sUnion hF)) (B.sUnion (B.sUnion hR)))
  suffices T = relMove P R x by rwa [← this]
  apply ZFSet.ext
  intro z
  rw [output_iff P B hR h hx hd]
  constructor
  · intro hz
    exact ((ht z (P.down hT hz)).mp hz).2
  · rintro ⟨y, hy, p, hp, w, hw, q, hq, hxy, hyw, hpq, rfl⟩
    exact (ht _ (B.pair hw hq)).mpr ⟨pair_mem_prod.mpr ⟨snd_bound hyw, snd_bound hpq⟩,
      y, hy, p, hp, w, hw, q, hq, hxy, hyw, hpq, rfl⟩

/-- Replacement is applied to the least child graphs.  Their union keeps
the canonical value at every shared node. -/
private theorem least_exists (B : GroundBase M) (hR : R ∈ M)
    (rep : CheckFormula.Replace M (Least M P.carrier R)) (sep : ImageSep M P.carrier R)
    (hx : x ∈ M) : ∃ F ∈ M, Least M P.carrier R x F := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    have child (y) (hy : y ∈ x) := ih y hy (P.down hx hy)
    obtain ⟨S, hS, spec⟩ := rep x hx (by
      intro y hy
      obtain ⟨F, hF, f⟩ := child y hy
      exact ⟨F, hF, f, fun _ hG g => least_unique hF hG f g⟩)
    have elem (F) (hf : F ∈ S) := (spec F (P.down hS hf)).mp hf
    have U : Correct P R (sUnion S) := by
      intro e he
      obtain ⟨F, hf, heF⟩ := mem_sUnion.mp he
      obtain ⟨_, _, f⟩ := elem F hf
      obtain ⟨a, ha, hv, eq, hd⟩ := correct P B hR f.1.1 e heF
      exact ⟨a, ha, hv, eq, fun y hy => mem_sUnion.mpr ⟨F, hf, hd y hy⟩⟩
    have dom (y) (hy : y ∈ x) : pair y (relMove P R y) ∈ sUnion S := by
      obtain ⟨F, hF, f⟩ := child y hy
      exact mem_sUnion.mpr ⟨F, (spec F hF).mpr ⟨y, hy, f⟩, canonical P B hR f.1⟩
    have hU := B.sUnion hS
    have hv := next_mem P B hR sep hx hU U dom
    let H := ({pair x (relMove P R x)} : ZFSet) ∪ sUnion S
    have root : pair x (relMove P R x) ∈ H := mem_union.mpr (.inl (mem_singleton.mpr rfl))
    have hH : Correct P R H := by
      intro e he
      rcases mem_union.mp he with hr | hu
      · exact ⟨x, hx, hv, mem_singleton.mp hr, fun y hy => mem_union.mpr (.inr (dom y hy))⟩
      obtain ⟨a, ha, hw, eq, hd⟩ := U e hu
      exact ⟨a, ha, hw, eq, fun y hy => mem_union.mpr (.inr (hd y hy))⟩
    refine ⟨H, B.union (B.singleton (B.pair hx hv)) hU, ⟨to_valid P B hR hH, _, hv, root⟩, ?_⟩
    intro K hK k e he
    have kr := canonical P B hR k
    rcases mem_union.mp he with hr | hu
    · rwa [mem_singleton.mp hr]
    obtain ⟨F, hf, heF⟩ := mem_sUnion.mp hu
    obtain ⟨y, hy, f⟩ := elem F hf
    exact f.2 K hK ⟨k.1, (valid_entry P k.1 kr).2.2.1 y hy⟩ e heF

private theorem make_graph (B : CheckFragment M) (hR : R ∈ M)
    (rep : CheckFormula.Replace M (Least M P.carrier R)) (sep : ImageSep M P.carrier R)
    (hx : x ∈ M) : ∃ X ∈ M, ∃ F ∈ M, x ∈ X ∧ TagRecursion P R X F := by
  obtain ⟨X, hX, hxX, htrans⟩ := transitiveCover P B hx
  obtain ⟨G, hG, g⟩ := least_exists P B.toGroundBase hR rep sep hX
  obtain ⟨v, _, hv⟩ := g.1.2
  have hd := (valid_entry P g.1.1 hv).2.2.1
  have hc := correct P B.toGroundBase hR g.1.1
  refine ⟨X, hX, G, hG, hxX, ?_, ?_, ?_⟩
  · exact fun τ hτ _ _ he => descend (fun a => a ∈ X) htrans (htrans τ hτ) he
  · intro τ hτ
    obtain ⟨ρ, _, hρ⟩ := hd τ hτ
    exact ⟨ρ, hρ⟩
  · intro τ _ ρ hρ z
    rw [(entry P hc hρ).1, mem_relMove]
    constructor
    · rintro ⟨σ, p, hp, q, hσ, hq, rfl⟩
      have hh := descend (fun a => pair a (relMove P R a) ∈ G)
        (fun _ ha => (entry P hc ha).2.2) (entry P hc hρ).2.2 hσ
      exact ⟨σ, ⟨p, hp⟩, _, q, hσ, hh, hq, rfl⟩
    · rintro ⟨σ, p, ν, q, hσ, hν, hq, rfl⟩
      exact ⟨σ, p.val, p.property, q, hσ, hq, congrArg (fun a => pair a q) (entry P hc hν).1⟩

end MoveSchema

/-- The two fixed schema instances suffice for the literal condition
transport on every internal forcing of this ground. -/
theorem move_of_sentences {M : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ moveSentences, s.Realize M []) : MoveClosure P := by
  have ev (s : Formula) (hs : s ∈ moveSentences) : s.eval M [] :=
    (realize_iff P (hM.base P) s (moveClosed s hs)).mp (h s hs)
  have rep : ∀ c ∈ M, ∀ r ∈ M, CheckFormula.Replace M (Least M c r) :=
    ev graphReplacement (by simp [moveSentences])
  have sep : ∀ c ∈ M, ∀ r ∈ M, ImageSep M c r :=
    ev imageSeparation (by simp [moveSentences])
  intro R hR x hx
  exact make_graph P (hM.checkFragment P) hR (rep _ P.carrier_mem _ hR)
    (sep _ P.carrier_mem _ hR) hx

end IU1082.Conventional
