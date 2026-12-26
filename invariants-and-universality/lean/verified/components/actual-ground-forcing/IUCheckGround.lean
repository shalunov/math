import IUActualGroundForcing

/-!
# Ground closure of check names

The four Replacement instances below are interpreted in the membership structure on
`M`. The unbounded quantifiers range over `M`, and bounded quantifiers over members
of `M` are absolute by transitivity. The ordered-pair terms abbreviate the usual
Kuratowski construction, available by Pairing. Only the proof of absoluteness
mentions the external recursively defined check name.
-/

namespace IUActualGroundForcing

universe u

open ZFSet

namespace CheckFormula

/-- Relativized Replacement for one formula. The existence and uniqueness
premise is part of the implication and must be proved for each use. -/
def Replace (M : ZFSet.{u}) (φ : ZFSet.{u} → ZFSet.{u} → Prop) : Prop :=
  ∀ a ∈ M, (∀ x ∈ a, ∃ y ∈ M, φ x y ∧ ∀ z ∈ M, φ x z → z = y) →
    ∃ b ∈ M, ∀ y ∈ M, y ∈ b ↔ ∃ x ∈ a, φ x y

/-- The domain is closed under membership. Each entry satisfies the
recursion equation, with `C` the set of all conditions. -/
def Valid (M C F : ZFSet.{u}) : Prop :=
  ∀ e ∈ F, ∃ x ∈ M, ∃ v ∈ M, e = pair x v ∧
    (∀ y ∈ x, ∃ w ∈ M, pair y w ∈ F) ∧
    ∀ z ∈ M, z ∈ v ↔ ∃ y ∈ x, ∃ w ∈ M, pair y w ∈ F ∧ ∃ p ∈ C, z = pair w p

def Covers (M C x F : ZFSet.{u}) : Prop :=
  Valid M C F ∧ ∃ v ∈ M, pair x v ∈ F

/-- Minimality is quantified only over the graphs in the model. -/
def LeastGraph (M C x F : ZFSet.{u}) : Prop :=
  Covers M C x F ∧ ∀ H ∈ M, Covers M C x H → ∀ e ∈ F, e ∈ H

def Flip (M F x z : ZFSet.{u}) : Prop :=
  ∃ v ∈ M, pair x v ∈ F ∧ z = pair v x

end CheckFormula

open CheckFormula

/-- Four fixed formulas for Replacement. No schema over arbitrary external
predicates and no assumption of the existence of any recursive graph. -/
structure CheckFragment (M : ZFSet.{u}) : Prop extends GroundBase M where
  graphs : ∀ C ∈ M, Replace M (LeastGraph M C)
  values : ∀ F ∈ M, Replace M (fun x v => pair x v ∈ F)
  flipped : ∀ F ∈ M, Replace M (Flip M F)
  domain : Replace M (fun e x => ∃ v ∈ M, e = pair x v)

namespace CheckFormula

variable {M : ZFSet.{u}} (P : InternalForcing M) {F x v : ZFSet.{u}}

/-- Nodes of a valid graph have the externally computed value. -/
theorem value_eq (B : GroundBase M) (h : Valid M P.carrier F)
    (he : pair x v ∈ F) : v = checkName P x := by
  induction x using ZFSet.inductionOn generalizing v with
  | _ x ih =>
    obtain ⟨a, ha, b, hb, hab, hdom, hstep⟩ := h _ he
    obtain ⟨rfl, rfl⟩ := pair_inj.mp hab
    refine ZFSet.ext fun z => ?_
    rw [mem_checkName]
    constructor
    · intro hz
      obtain ⟨y, hy, w, _, hw, p, hp, rfl⟩ := (hstep z (P.down hb hz)).mp hz
      exact ⟨y, hy, p, hp, congrArg (fun t => pair t p) (ih y hy hw)⟩
    · rintro ⟨y, hy, p, hp, rfl⟩
      obtain ⟨w, hwM, hw⟩ := hdom y hy
      rw [← ih y hy hw]
      exact (hstep _ (B.pair hwM (P.down P.carrier_mem hp))).mpr ⟨y, hy, w, hwM, hw, p, hp, rfl⟩

/-- External description convenient for unions of overlapping graphs. -/
def Correct (F : ZFSet.{u}) : Prop :=
  ∀ e ∈ F, ∃ x ∈ M, checkName P x ∈ M ∧ e = pair x (checkName P x) ∧
    ∀ y ∈ x, pair y (checkName P y) ∈ F

theorem correct (B : GroundBase M) (h : Valid M P.carrier F) : Correct P F := by
  intro e he
  obtain ⟨x, hx, v, hv, rfl, hdom, _⟩ := h _ he
  obtain rfl := value_eq P B h he
  refine ⟨x, hx, hv, rfl, fun y hy => ?_⟩
  obtain ⟨w, _, hw⟩ := hdom y hy
  rwa [← value_eq P B h hw]

theorem entry (h : Correct P F) (he : pair x v ∈ F) :
    v = checkName P x ∧ checkName P x ∈ M ∧ ∀ y ∈ x, pair y (checkName P y) ∈ F := by
  obtain ⟨a, _, hM, hEq, hdom⟩ := h _ he
  obtain ⟨rfl, rfl⟩ := pair_inj.mp hEq
  exact ⟨rfl, hM, hdom⟩

theorem valid (h : Correct P F) : Valid M P.carrier F := by
  intro e he
  obtain ⟨x, hx, hM, rfl, hdom⟩ := h e he
  refine ⟨x, hx, _, hM, rfl, ?_, ?_⟩
  · exact fun y hy => ⟨_, (entry P h (hdom y hy)).2.1, hdom y hy⟩
  intro z _
  rw [mem_checkName]
  constructor
  · rintro ⟨y, hy, p, hp, rfl⟩
    exact ⟨y, hy, _, (entry P h (hdom y hy)).2.1, hdom y hy, p, hp, rfl⟩
  · rintro ⟨y, hy, w, _, hw, p, hp, rfl⟩
    exact ⟨y, hy, p, hp, congrArg (fun t => pair t p) (entry P h hw).1⟩

theorem least_unique {C H : ZFSet.{u}} (hF : F ∈ M) (hH : H ∈ M)
    (f : LeastGraph M C x F) (g : LeastGraph M C x H) : H = F :=
  ZFSet.ext fun e => ⟨g.2 _ hF f.1 e, f.2 _ hH g.1 e⟩

/-- Evaluation on all children followed by Cartesian product with the
conditions constructs the next value inside the model. -/
theorem next_mem (B : CheckFragment M) (hx : x ∈ M) (hF : F ∈ M)
    (h : Correct P F) (hd : ∀ y ∈ x, pair y (checkName P y) ∈ F) :
    checkName P x ∈ M := by
  obtain ⟨R, hR, spec⟩ := B.values F hF x hx fun y hy =>
    ⟨_, (entry P h (hd y hy)).2.1, hd y hy, fun _ _ hw => (entry P h hw).1⟩
  suffices checkName P x = prod R P.carrier by
    rw [this]
    exact B.prod hR P.carrier_mem
  refine ZFSet.ext fun z => ?_
  rw [mem_checkName, mem_prod]
  constructor
  · rintro ⟨y, hy, p, hp, rfl⟩
    have hM := (entry P h (hd y hy)).2.1
    exact ⟨_, (spec _ hM).mpr ⟨_, hy, hd y hy⟩, p, hp, rfl⟩
  · rintro ⟨w, hw, p, hp, rfl⟩
    obtain ⟨y, hy, hyw⟩ := (spec w (P.down hR hw)).mp hw
    exact ⟨y, hy, p, hp, congrArg (fun t => pair t p) (entry P h hyw).1⟩

theorem canonical (B : GroundBase M) (h : Covers M P.carrier x F) :
    pair x (checkName P x) ∈ F := by
  obtain ⟨v, _, hv⟩ := h.2
  rwa [← value_eq P B h.1 hv]

/-- Replacement gathers the least child graphs. Their union agrees on
all overlaps by `value_eq`, so adjoining the root yields the least graph
for the parent. -/
theorem exists_least (B : CheckFragment M) (hx : x ∈ M) :
    ∃ H ∈ M, LeastGraph M P.carrier x H := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    have child (y) (hy : y ∈ x) := ih y hy (P.down hx hy)
    obtain ⟨S, hS, spec⟩ := B.graphs P.carrier P.carrier_mem x hx (by
      intro y hy
      obtain ⟨F, hF, h⟩ := child y hy
      exact ⟨F, hF, h, fun _ hH g => least_unique hF hH h g⟩)
    have member (F) (hf : F ∈ S) := (spec F (P.down hS hf)).mp hf
    have U : Correct P (sUnion S) := by
      intro e he
      obtain ⟨F, hf, heF⟩ := mem_sUnion.mp he
      obtain ⟨_, _, hg⟩ := member F hf
      obtain ⟨a, ha, hv, heq, hd⟩ := correct P B.toGroundBase hg.1.1 e heF
      exact ⟨a, ha, hv, heq, fun y hy => mem_sUnion.mpr ⟨F, hf, hd y hy⟩⟩
    have dom (y) (hy : y ∈ x) : pair y (checkName P y) ∈ sUnion S := by
      obtain ⟨F, hF, h⟩ := child y hy
      exact mem_sUnion.mpr ⟨F, (spec F hF).mpr ⟨y, hy, h⟩, canonical P B.toGroundBase h.1⟩
    have hU := B.sUnion hS
    have hv := next_mem P B hx hU U dom
    let H := ({pair x (checkName P x)} : ZFSet) ∪ sUnion S
    have root : pair x (checkName P x) ∈ H := mem_union.mpr (.inl (mem_singleton.mpr rfl))
    have hH : Correct P H := by
      intro e he
      rcases mem_union.mp he with hr | hu
      · exact ⟨x, hx, hv, mem_singleton.mp hr, fun y hy => mem_union.mpr (.inr (dom y hy))⟩
      obtain ⟨a, ha, hw, heq, hd⟩ := U e hu
      exact ⟨a, ha, hw, heq, fun y hy => mem_union.mpr (.inr (hd y hy))⟩
    refine ⟨H, B.toGroundBase.union (B.toGroundBase.singleton (B.toGroundBase.pair hx hv)) hU,
      ⟨valid P hH, _, hv, root⟩, ?_⟩
    intro K hK k e he
    have kr := canonical P B.toGroundBase k
    rcases mem_union.mp he with hr | hu
    · rwa [mem_singleton.mp hr]
    obtain ⟨F, hf, heF⟩ := mem_sUnion.mp hu
    obtain ⟨y, hy, hg⟩ := member F hf
    have k' := correct P B.toGroundBase k.1
    have ky := (entry P k' kr).2.2 y hy
    exact hg.2 K hK ⟨k.1, _, (entry P k' ky).2.1, ky⟩ e heF

end CheckFormula

variable {M : ZFSet.{u}} (P : InternalForcing M)

theorem checkName_mem (B : CheckFragment M) {x} (hx : x ∈ M) : checkName P x ∈ M := by
  obtain ⟨_, _, h⟩ := exists_least P B hx
  obtain ⟨v, hv, he⟩ := h.1.2
  rwa [← value_eq P B.toGroundBase h.1.1 he]

theorem checkGraph (B : CheckFragment M) {x : ZFSet.{u}} (hx : x ∈ M) :
    ∃ F ∈ M, Covers M P.carrier x F := by
  obtain ⟨F, hF, h⟩ := exists_least P B hx
  exact ⟨F, hF, h.1⟩

include P in
/-- Projection of the constructed graph supplies a transitive set in the
model, even without separately assuming transitive closure. -/
theorem transitiveCover (B : CheckFragment M) {x : ZFSet.{u}} (hx : x ∈ M) :
    ∃ A ∈ M, x ∈ A ∧ ∀ y ∈ A, ∀ z ∈ y, z ∈ A := by
  obtain ⟨F, hF, h⟩ := checkGraph P B hx
  obtain ⟨A, hA, spec⟩ := B.domain F hF (by
    intro e he
    obtain ⟨y, hy, w, hw, rfl, _⟩ := h.1 e he
    refine ⟨y, hy, ⟨w, hw, rfl⟩, ?_⟩
    rintro z _ ⟨v, _, heq⟩
    exact (pair_inj.mp heq).1.symm)
  obtain ⟨w, hw, hwF⟩ := h.2
  refine ⟨A, hA, (spec x hx).mpr ⟨_, hwF, w, hw, rfl⟩, ?_⟩
  intro y hy z hz
  have hyM := P.down hA hy
  obtain ⟨_, he, v, _, rfl⟩ := (spec y hyM).mp hy
  obtain ⟨a, _, b, _, heq, hdom, _⟩ := h.1 _ he
  obtain ⟨rfl, rfl⟩ := pair_inj.mp heq
  obtain ⟨u, hu, huF⟩ := hdom z hz
  exact (spec z (P.down hyM hz)).mpr ⟨_, huF, u, hu, rfl⟩

/-- Reverse the pairs of the check graph restricted to the conditions,
using the single Replacement instance for `Flip`. -/
theorem genericName_mem (B : CheckFragment M) : genericName P ∈ M := by
  obtain ⟨F, hF, h⟩ := checkGraph P B P.carrier_mem
  have hc := correct P B.toGroundBase h.1
  have hd := (entry P hc (canonical P B.toGroundBase h)).2.2
  have image (p) (hp : p ∈ P.carrier) : pair (checkName P p) p ∈ M :=
    B.toGroundBase.pair (entry P hc (hd p hp)).2.1 (P.down P.carrier_mem hp)
  have flip (p) (hp : p ∈ P.carrier) : Flip M F p (pair (checkName P p) p) :=
    ⟨_, (entry P hc (hd p hp)).2.1, hd p hp, rfl⟩
  have unique (p z) (hz : Flip M F p z) : z = pair (checkName P p) p := by
    obtain ⟨v, _, hv, rfl⟩ := hz
    exact congrArg (fun t => pair t p) (entry P hc hv).1
  obtain ⟨R, hR, spec⟩ := B.flipped F hF _ P.carrier_mem fun p hp =>
    ⟨_, image p hp, flip p hp, fun z _ => unique p z⟩
  suffices genericName P = R by rwa [this]
  refine ZFSet.ext fun z => ?_
  rw [mem_genericName]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (spec _ (image p hp)).mpr ⟨_, hp, flip p hp⟩
  · intro hz
    obtain ⟨p, hp, hf⟩ := (spec z (P.down hR hz)).mp hz
    exact ⟨p, hp, unique p z hf⟩

end IUActualGroundForcing
