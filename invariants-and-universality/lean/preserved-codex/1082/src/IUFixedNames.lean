import IUActualGround

/-!
## Pairing, Union and Cartesian products in a valuation extension

The only additional sentences concern bounded construction of names
in the original transitive set. Their formulas contain no generic filter.
For both Union and Cartesian product the tags on the new name are common
refinements of the two tags used in its construction.
-/

set_option autoImplicit false
noncomputable section

namespace IU1082.Conventional

open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

namespace NameSchema

def upTest (c x y u : Tm) : Fm :=
  A fun e => equiv (member e u) (Eb c fun p =>
    either (equal e (pack x p)) (equal e (pack y p)))

def ordTest (c x y w : Tm) : Fm :=
  E fun u => E fun v =>
    both (upTest c x x u) (both (upTest c x y v) (upTest c u v w))

def unionTest (c o d a e : Tm) : Fm :=
  Eb d fun x => Eb d fun y => Eb c fun p => Eb c fun q => Eb c fun r =>
    both (member (pack y p) a) (both (member (pack x q) y)
      (both (member (pack r p) o) (both (member (pack r q) o) (equal e (pack x r)))))

def productTest (c o d v a b e : Tm) : Fm :=
  Eb d fun x => Eb d fun y => Eb c fun p => Eb c fun q => Eb c fun r =>
    both (member (pack x p) a) (both (member (pack y q) b)
      (both (member (pack r p) o) (both (member (pack r q) o)
        (Eb v fun w => both (ordTest c x y w) (equal e (pack w r))))))

def unionSeparation : Formula :=
  (A fun c => A fun o => A fun d => A fun a => A fun s =>
    separate s (unionTest c o d a)) 0

def productSeparation : Formula :=
  (A fun c => A fun o => A fun d => A fun v => A fun a => A fun b => A fun s =>
    separate s (productTest c o d v a b)) 0

end NameSchema

open NameSchema

def nameSentences : List Formula := [unionSeparation, productSeparation]

theorem nameClosed (s : Formula) (hs : s ∈ nameSentences) : s.Scoped 0 := by
  simp only [nameSentences, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> decide

namespace NameSchema

def UpTest (M C x y u : ZFSet.{0}) : Prop :=
  ∀ e ∈ M, e ∈ u ↔ ∃ p ∈ C, e = pair x p ∨ e = pair y p

def OrdTest (M C x y w : ZFSet.{0}) : Prop :=
  ∃ u ∈ M, ∃ v ∈ M, UpTest M C x x u ∧ UpTest M C x y v ∧ UpTest M C u v w

private def UnionTest (C O D a e : ZFSet.{0}) : Prop :=
  ∃ x ∈ D, ∃ y ∈ D, ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C,
    pair y p ∈ a ∧ pair x q ∈ y ∧ pair r p ∈ O ∧ pair r q ∈ O ∧ e = pair x r

private def ProductTest (M C O D V a b e : ZFSet.{0}) : Prop :=
  ∃ x ∈ D, ∃ y ∈ D, ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C,
    pair x p ∈ a ∧ pair y q ∈ b ∧ pair r p ∈ O ∧ pair r q ∈ O ∧
    ∃ w ∈ V, OrdTest M C x y w ∧ e = pair w r

private def UnionSep (M C O : ZFSet.{0}) : Prop :=
  ∀ D ∈ M, ∀ a ∈ M, ∀ S ∈ M, DecisionFormula.Separate M S (UnionTest C O D a)

private def ProductSep (M C O : ZFSet.{0}) : Prop :=
  ∀ D ∈ M, ∀ V ∈ M, ∀ a ∈ M, ∀ b ∈ M, ∀ S ∈ M,
    DecisionFormula.Separate M S (ProductTest M C O D V a b)

variable {M : ZFSet.{0}} (P : InternalForcing M)

def up (x y : ZFSet.{0}) : ZFSet.{0} := prod ({x, y} : ZFSet) P.carrier
def ord (x y : ZFSet.{0}) : ZFSet.{0} := up P (up P x x) (up P x y)

variable {x y u a b : ZFSet.{0}}

theorem up_mem (B : GroundBase M) (hx : x ∈ M) (hy : y ∈ M) :
    up P x y ∈ M :=
  B.prod (B.upair hx hy) P.carrier_mem

theorem up_iff (B : GroundBase M) (hx : x ∈ M) (hy : y ∈ M) (hu : u ∈ M) :
    UpTest M P.carrier x y u ↔ u = up P x y := by
  have spec (e : ZFSet.{0}) : e ∈ up P x y ↔ ∃ p ∈ P.carrier, e = pair x p ∨ e = pair y p := by
    rw [up, mem_prod]
    constructor
    · rintro ⟨z, hz, p, hp, rfl⟩
      rcases mem_pair.mp hz with rfl | rfl
      · exact ⟨p, hp, .inl rfl⟩
      · exact ⟨p, hp, .inr rfl⟩
    · rintro ⟨p, hp, rfl | rfl⟩
      · exact ⟨x, mem_pair.mpr (.inl rfl), p, hp, rfl⟩
      · exact ⟨y, mem_pair.mpr (.inr rfl), p, hp, rfl⟩
  constructor
  · intro h
    apply ZFSet.ext
    intro e
    exact ⟨fun he => (spec e).mpr ((h e (P.down hu he)).mp he),
      fun he => (h e (P.down (up_mem P B hx hy) he)).mpr ((spec e).mp he)⟩
  · rintro rfl
    exact fun e _ => spec e

theorem ord_iff (B : GroundBase M) (hx : x ∈ M) (hy : y ∈ M) (hu : u ∈ M) :
    OrdTest M P.carrier x y u ↔ u = ord P x y := by
  constructor
  · rintro ⟨s, hs, t, ht, h₁, h₂, h₃⟩
    rw [(up_iff P B hs ht hu).mp h₃, (up_iff P B hx hx hs).mp h₁, (up_iff P B hx hy ht).mp h₂]
    rfl
  · rintro rfl
    have hs := up_mem P B hx hx
    have ht := up_mem P B hx hy
    exact ⟨_, hs, _, ht, (up_iff P B hx hx hs).mpr rfl, (up_iff P B hx hy ht).mpr rfl,
      (up_iff P B hs ht hu).mpr rfl⟩

theorem up_hereditary (hx : HereditaryName P x) (hy : HereditaryName P y) :
    HereditaryName P (up P x y) := by
  apply (hereditaryName_iff P _).mpr
  intro e he
  obtain ⟨z, hz, p, hp, rfl⟩ := mem_prod.mp he
  refine ⟨z, ⟨p, hp⟩, rfl, ?_⟩
  rcases mem_pair.mp hz with rfl | rfl
  · exact hx
  · exact hy

theorem ord_hereditary (hx : HereditaryName P x) (hy : HereditaryName P y) :
    HereditaryName P (ord P x y) :=
  up_hereditary P (up_hereditary P hx hx) (up_hereditary P hx hy)

variable {G : Set P.Conditions}

theorem val_up (hG : G.Nonempty) (x y : ZFSet.{0}) :
    val P G (up P x y) = ({val P G x, val P G y} : ZFSet) := by
  obtain ⟨p, hp⟩ := hG
  apply ZFSet.ext
  intro z
  rw [mem_val, mem_pair]
  constructor
  · rintro ⟨t, q, he, _, rfl⟩
    rcases mem_pair.mp (pair_mem_prod.mp he).1 with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨x, p, pair_mem_prod.mpr ⟨mem_pair.mpr (.inl rfl), p.property⟩, hp, rfl⟩
    · exact ⟨y, p, pair_mem_prod.mpr ⟨mem_pair.mpr (.inr rfl), p.property⟩, hp, rfl⟩

theorem val_ord (hG : G.Nonempty) (x y : ZFSet.{0}) :
    val P G (ord P x y) = pair (val P G x) (val P G y) := by
  rw [ord, val_up P hG, val_up P hG, val_up P hG, pair_eq_singleton]
  rfl

private theorem up_bound {D : ZFSet.{0}} (hx : x ∈ D) (hy : y ∈ D) :
    up P x y ⊆ prod D P.carrier := by
  intro e he
  obtain ⟨z, hz, p, hp, rfl⟩ := mem_prod.mp he
  refine pair_mem_prod.mpr ⟨?_, hp⟩
  rcases mem_pair.mp hz with rfl | rfl
  · exact hx
  · exact hy

/-- Only the subsets belonging to the ground count in each power set. -/
private theorem ord_bound (B : BaseFragment M) {D : ZFSet.{0}} (hD : D ∈ M) :
    ∃ V ∈ M, ∀ x ∈ D, ∀ y ∈ D, ord P x y ∈ V := by
  have B₀ := groundBase P B
  obtain ⟨U, hU, us⟩ := B.internal_power P (B₀.prod hD P.carrier_mem)
  obtain ⟨V, hV, vs⟩ := B.internal_power P (B₀.prod hU P.carrier_mem)
  have hu (s) (hs : s ∈ D) (t) (ht : t ∈ D) : up P s t ∈ U :=
    (us _ (up_mem P B₀ (P.down hD hs) (P.down hD ht))).mpr (up_bound P hs ht)
  refine ⟨V, hV, ?_⟩
  intro s hs t ht
  have hu₁ := hu s hs s hs
  have hu₂ := hu s hs t ht
  exact (vs _ (up_mem P B₀ (P.down hU hu₁) (P.down hU hu₂))).mpr (up_bound P hu₁ hu₂)

private theorem cover_child {D p : ZFSet.{0}} (tr : ∀ s ∈ D, ∀ t ∈ s, t ∈ D)
    (ha : a ∈ D) (hx : pair x p ∈ a) : x ∈ D :=
  tr {x} (tr _ (tr _ ha _ hx) _ (mem_insert _ _)) _ (mem_singleton.mpr rfl)

private theorem union_extension (B : CheckFragment M) (sep : UnionSep M P.carrier P.orderCode)
    (hG : Generic P G) (ha : a ∈ M) (na : HereditaryName P a) :
    sUnion (val P G a) ∈ extension P G := by
  obtain ⟨D, hD, haD, tr⟩ := transitiveCover P B ha
  obtain ⟨T, hT, ht⟩ := sep _ hD _ ha _ (B.prod hD P.carrier_mem)
  have spec (e : ZFSet.{0}) : e ∈ T ↔ ∃ (x y : ZFSet.{0}) (p q r : P.Conditions),
      pair y p.val ∈ a ∧ pair x q.val ∈ y ∧ P.le r p ∧ P.le r q ∧ e = pair x r.val := by
    constructor
    · intro he
      obtain ⟨x, _, y, _, p, hp, q, hq, r, hr, hy, hx, h₁, h₂, rfl⟩ :=
        ((ht _ (P.down hT he)).mp he).2
      exact ⟨x, y, ⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩, hy, hx, h₁, h₂, rfl⟩
    · rintro ⟨x, y, p, q, r, hy, hx, h₁, h₂, rfl⟩
      have hyD := cover_child tr haD hy
      have hxD := cover_child tr hyD hx
      have he := B.toGroundBase.pair (P.down hD hxD) (P.down P.carrier_mem r.property)
      exact (ht _ he).mpr ⟨pair_mem_prod.mpr ⟨hxD, r.property⟩, x, hxD, y, hyD,
        _, p.property, _, q.property, _, r.property, hy, hx, h₁, h₂, rfl⟩
  refine (mem_extension P G _).mpr ⟨T, hT, (hereditaryName_iff P T).mpr ?_, ?_⟩
  · intro e he
    obtain ⟨x, y, p, q, r, hy, hx, _, _, rfl⟩ := (spec e).mp he
    exact ⟨x, r, rfl, hereditary_child P (hereditary_child P na hy) hx⟩
  · apply ZFSet.ext
    intro z
    rw [mem_sUnion, mem_val]
    constructor
    · rintro ⟨w, hw, hz⟩
      obtain ⟨y, p, hy, hp, rfl⟩ := (mem_val P G a w).mp hw
      obtain ⟨x, q, hx, hq, rfl⟩ := (mem_val P G y z).mp hz
      obtain ⟨r, hr, h₁, h₂⟩ := hG.directed hp hq
      exact ⟨x, r, (spec _).mpr ⟨x, y, p, q, r, hy, hx, h₁, h₂, rfl⟩, hr, rfl⟩
    · rintro ⟨s, t, he, htG, rfl⟩
      obtain ⟨x, y, p, q, r, hy, hx, h₁, h₂, eq⟩ := (spec _).mp he
      obtain ⟨rfl, et⟩ := pair_inj.mp eq
      have hr : r ∈ G := (show t = r from Subtype.ext et) ▸ htG
      exact ⟨val P G y, (mem_val P G a _).mpr ⟨y, p, hy, hG.upward hr h₁, rfl⟩,
        (mem_val P G y _).mpr ⟨_, q, hx, hG.upward hr h₂, rfl⟩⟩

private theorem product_extension (hM : ModelsGround M)
    (sep : ProductSep M P.carrier P.orderCode) (hG : Generic P G)
    (ha : a ∈ M) (hb : b ∈ M) (na : HereditaryName P a) (nb : HereditaryName P b) :
    prod (val P G a) (val P G b) ∈ extension P G := by
  have B := (hM.checkFragment P).toGroundBase
  obtain ⟨D, hD, hab, tr⟩ := transitiveCover P (hM.checkFragment P) (B.upair ha hb)
  have haD := tr _ hab a (mem_pair.mpr (.inl rfl))
  have hbD := tr _ hab b (mem_pair.mpr (.inr rfl))
  obtain ⟨V, hV, bound⟩ := ord_bound P (hM.base P) hD
  obtain ⟨T, hT, ht⟩ := sep _ hD _ hV _ ha _ hb _ (B.prod hV P.carrier_mem)
  have spec (e : ZFSet.{0}) : e ∈ T ↔ ∃ (x y : ZFSet.{0}) (p q r : P.Conditions),
      pair x p.val ∈ a ∧ pair y q.val ∈ b ∧ P.le r p ∧ P.le r q ∧
      e = pair (ord P x y) r.val := by
    constructor
    · intro he
      obtain ⟨x, hxD, y, hyD, p, hp, q, hq, r, hr, hx, hy, h₁, h₂, w, hw, h, rfl⟩ :=
        ((ht _ (P.down hT he)).mp he).2
      have ew := (ord_iff P B (P.down hD hxD) (P.down hD hyD) (P.down hV hw)).mp h
      exact ⟨x, y, ⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩, hx, hy, h₁, h₂, congrArg (fun w => pair w r) ew⟩
    · rintro ⟨x, y, p, q, r, hx, hy, h₁, h₂, rfl⟩
      have hxD := cover_child tr haD hx
      have hyD := cover_child tr hbD hy
      have hw := bound x hxD y hyD
      have he := B.pair (P.down hV hw) (P.down P.carrier_mem r.property)
      have test := (ord_iff P B (P.down hD hxD) (P.down hD hyD) (P.down hV hw)).mpr rfl
      exact (ht _ he).mpr ⟨pair_mem_prod.mpr ⟨hw, r.property⟩, x, hxD, y, hyD,
        _, p.property, _, q.property, _, r.property, hx, hy, h₁, h₂, _, hw, test, rfl⟩
  refine (mem_extension P G _).mpr ⟨T, hT, (hereditaryName_iff P T).mpr ?_, ?_⟩
  · intro e he
    obtain ⟨x, y, p, q, r, hx, hy, _, _, rfl⟩ := (spec e).mp he
    exact ⟨_, r, rfl, ord_hereditary P (hereditary_child P na hx) (hereditary_child P nb hy)⟩
  · apply ZFSet.ext
    intro z
    rw [mem_prod, mem_val]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨x, p, hx, hp, rfl⟩ := (mem_val P G a u).mp hu
      obtain ⟨y, q, hy, hq, rfl⟩ := (mem_val P G b v).mp hv
      obtain ⟨r, hr, h₁, h₂⟩ := hG.directed hp hq
      exact ⟨_, r, (spec _).mpr ⟨x, y, p, q, r, hx, hy, h₁, h₂, rfl⟩, hr,
        (val_ord P hG.nonempty x y).symm⟩
    · rintro ⟨s, t, he, htG, rfl⟩
      obtain ⟨x, y, p, q, r, hx, hy, h₁, h₂, eq⟩ := (spec _).mp he
      obtain ⟨rfl, et⟩ := pair_inj.mp eq
      have hr : r ∈ G := (show t = r from Subtype.ext et) ▸ htG
      exact ⟨_, (mem_val P G a _).mpr ⟨x, p, hx, hG.upward hr h₁, rfl⟩,
        _, (mem_val P G b _).mpr ⟨y, q, hy, hG.upward hr h₂, rfl⟩, val_ord P hG.nonempty x y⟩

end NameSchema

/-- Elementary closure on the literal set of values of hereditary names. -/
theorem extension_base {M : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ nameSentences, s.Realize M []) {G : Set P.Conditions} (hG : Generic P G) :
    GroundBase (extension P G) := by
  have ev (s : Formula) (hs : s ∈ nameSentences) : s.eval M [] :=
    (realize_iff P (hM.base P) s (nameClosed s hs)).mp (h s hs)
  have hu : ∀ C ∈ M, ∀ O ∈ M, UnionSep M C O :=
    ev unionSeparation (by simp [nameSentences])
  have hp : ∀ C ∈ M, ∀ O ∈ M, ProductSep M C O :=
    ev productSeparation (by simp [nameSentences])
  constructor
  · intro x y hx hy
    obtain ⟨a, ha, na, rfl⟩ := (mem_extension P G x).mp hx
    obtain ⟨b, hb, nb, rfl⟩ := (mem_extension P G y).mp hy
    exact (mem_extension P G _).mpr ⟨_, up_mem P (groundBase P (hM.base P)) ha hb,
      up_hereditary P na nb, (val_up P hG.nonempty a b).symm⟩
  · intro x hx
    obtain ⟨a, ha, na, rfl⟩ := (mem_extension P G x).mp hx
    exact union_extension P (hM.checkFragment P) (hu _ P.carrier_mem _ P.order_mem) hG ha na
  · intro x y hx hy
    obtain ⟨a, ha, na, rfl⟩ := (mem_extension P G x).mp hx
    obtain ⟨b, hb, nb, rfl⟩ := (mem_extension P G y).mp hy
    exact product_extension P hM (hp _ P.carrier_mem _ P.order_mem) hG ha hb na nb

end IU1082.Conventional
