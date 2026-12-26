import IU13BGeneric
import IU13BClosure

/-! Internal readback of §13.B.1. The carrier consists of Kuratowski triples,
not names modulo a presumed generic-equivalence relation. The finite stem is
recorded by its length and by its index under a fixed numbering of all stems.
The assignment and commitments have their actual set graphs. -/
noncomputable section
namespace IU13B.Internal
open IUActualGroundForcing IU13B.First.Ground ZFSet
open scoped Classical

variable {M : Z} {S : Stock}

def width (n : ℕ) : Z := range fun i : Fin n => digit i.val

theorem width_iff (k n : ℕ) : digit k ∈ width n ↔ k < n := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_range.mp h
    exact digit_inj hi ▸ i.isLt
  · exact fun h => mem_range.mpr ⟨⟨k,h⟩,rfl⟩

def holds (H : Finset C) : Z := range fun x : H => tape x.val

theorem holds_iff (x : C) (H : Finset C) : tape x ∈ holds H ↔ x ∈ H := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_range.mp h
    exact tape_inj hi ▸ i.property
  · exact fun h => mem_range.mpr ⟨⟨x,h⟩,rfl⟩

def code (e : Stem ↪ ℕ) (p : R) : Z :=
  pair (graph p.a) (pair (width p.b.s.len) (pair (digit (e p.b.s)) (holds p.b.H)))

theorem graph_inj : Function.Injective graph := by
  intro a b h
  have k : a.Ext b := graph_ext.mp (by rw [h])
  have l : b.Ext a := graph_ext.mp (by rw [h])
  have e : a.val = b.val := by
    funext x
    cases u : a.val x with
    | some y => exact (l x y u).symm
    | none =>
      cases v : b.val x with
      | none => rfl
      | some y => exact u.symm.trans (k x y v)
  cases a
  cases b
  congr

variable (e : Stem ↪ ℕ)

theorem code_inj : Function.Injective (code e) := by
  rintro ⟨a,⟨s,H⟩,h⟩ ⟨b,⟨t,J⟩,k⟩ eq
  obtain ⟨hab,hb⟩ := pair_inj.mp eq
  obtain ⟨hs,hH⟩ := pair_inj.mp (pair_inj.mp hb).2
  have ha : a = b := graph_inj hab
  have ht : s = t := e.injective (digit_inj hs)
  have hj : H = J := by
    ext x
    exact (holds_iff x H).symm.trans (hH.symm ▸ holds_iff x J : tape x ∈ holds H ↔ x ∈ J)
  subst b t J
  rfl

def carrier (S : Stock) : Z := range (fun p : S.pool => code e p.val)
def order (S : Stock) : Z :=
  range fun z : {z : S.pool × S.pool // z.1.val.Ext z.2.val} =>
    pair (code e z.val.1.val) (code e z.val.2.val)

theorem in_carrier {p : R} (hp : p ∈ S.pool) : code e p ∈ carrier e S :=
  mem_range.mpr ⟨⟨p,hp⟩,rfl⟩

theorem order_iff {p q : R} (hp : p ∈ S.pool) (hq : q ∈ S.pool) :
    pair (code e p) (code e q) ∈ order e S ↔ p.Ext q := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := mem_range.mp h
    obtain ⟨a,b⟩ := pair_inj.mp hu
    rw [← code_inj e a, ← code_inj e b]
    exact u.property
  · exact fun h => mem_range.mpr ⟨⟨(⟨p,hp⟩, ⟨q,hq⟩),h⟩,rfl⟩

def poset (P : InternalForcing M) (hc : carrier e S ∈ M) (ho : order e S ∈ M) :
    InternalForcing M where
  down := P.down
  carrier := carrier e S
  orderCode := order e S
  carrier_mem := hc
  order_mem := ho
  order_sub := by
    intro z hz
    obtain ⟨u,rfl⟩ := mem_range.mp hz
    exact pair_mem_prod.mpr ⟨in_carrier e u.val.1.property, in_carrier e u.val.2.property⟩
  refl := by
    rintro ⟨_,h⟩
    obtain ⟨p,rfl⟩ := mem_range.mp h
    exact (order_iff e p.property p.property).mpr (R.ext_refl _)
  trans := by
    rintro ⟨_,h⟩ ⟨_,i⟩ ⟨_,j⟩
    obtain ⟨p,rfl⟩ := mem_range.mp h
    obtain ⟨q,rfl⟩ := mem_range.mp i
    obtain ⟨u,rfl⟩ := mem_range.mp j
    intro a b
    exact (order_iff e p.property u.property).mpr
      (((order_iff e p.property q.property).mp a).trans ((order_iff e q.property u.property).mp b))

/-! Four elementary instances of Separation in the supplied ground.
The numbering is irrelevant to these formulas. -/
namespace Syntax
open IUActualGroundForcing.Membership
inductive Req where | long | commit | decide | first

def Req.form : Req → Formula
  | .long => (A fun c => A fun n => IUActualGroundForcing.Membership.separate c fun p =>
      IUActualGroundForcing.Membership.E fun a => IUActualGroundForcing.Membership.E fun w => IUActualGroundForcing.Membership.E fun b => both (equal p (IUActualGroundForcing.Membership.pack a (IUActualGroundForcing.Membership.pack w b))) (member n w)) 0
  | .commit => (A fun c => A fun x => IUActualGroundForcing.Membership.separate c fun p =>
      IUActualGroundForcing.Membership.E fun a => IUActualGroundForcing.Membership.E fun w => IUActualGroundForcing.Membership.E fun s => IUActualGroundForcing.Membership.E fun h =>
        both (equal p (IUActualGroundForcing.Membership.pack a (IUActualGroundForcing.Membership.pack w (IUActualGroundForcing.Membership.pack s h)))) (member x h)) 0
  | .decide => (A fun c => A fun o => A fun p => IUActualGroundForcing.Membership.separate c fun q =>
      either (member (IUActualGroundForcing.Membership.pack q p) o) (negation (Eb c fun t =>
        both (member (IUActualGroundForcing.Membership.pack t q) o) (member (IUActualGroundForcing.Membership.pack t p) o)))) 0
  | .first => (A fun c => A fun d => IUActualGroundForcing.Membership.separate c fun p =>
      IUActualGroundForcing.Membership.E fun a => IUActualGroundForcing.Membership.E fun b => both (equal p (IUActualGroundForcing.Membership.pack a b)) (member a d)) 0

theorem closed (i : Req) : i.form.Scoped 0 := by cases i <;> decide

end Syntax

def ModelsCuts (M : Z) := ∀ i : Syntax.Req, i.form.Realize M []

def Long (M n p : Z) :=
  ∃ a ∈ M, ∃ w ∈ M, ∃ b ∈ M, p = pair a (pair w b) ∧ n ∈ w
def Commit (M x p : Z) :=
  ∃ a ∈ M, ∃ w ∈ M, ∃ s ∈ M, ∃ h ∈ M, p = pair a (pair w (pair s h)) ∧ x ∈ h
def Split (c o p q : Z) :=
  pair q p ∈ o ∨ ¬∃ t ∈ c, pair t q ∈ o ∧ pair t p ∈ o
def Proj (M d p : Z) :=
  ∃ a ∈ M, ∃ b ∈ M, p = pair a b ∧ a ∈ d

structure Cuts (M : Z) : Prop where
  long : ∀ c ∈ M, ∀ n ∈ M, DecisionFormula.Separate M c (Long M n)
  commit : ∀ c ∈ M, ∀ x ∈ M, DecisionFormula.Separate M c (Commit M x)
  split : ∀ c ∈ M, ∀ o ∈ M, ∀ p ∈ M, DecisionFormula.Separate M c (Split c o p)
  proj : ∀ c ∈ M, ∀ d ∈ M, DecisionFormula.Separate M c (Proj M d)

variable (P : InternalForcing M)
include P in
theorem cuts (B : ModelsGround M) (H : ModelsCuts M) : Cuts M := by
  have eval (i : Syntax.Req) : i.form.eval M [] :=
    (IUActualGroundForcing.Membership.realize_iff P (B.base P) _ (Syntax.closed i)).mp (H i)
  exact ⟨eval .long, eval .commit, eval .decide, eval .first⟩

include P in
theorem parts {a b : Z} (h : pair a b ∈ M) : a ∈ M ∧ b ∈ M :=
  ⟨P.down (P.down h (mem_insert _ _)) (mem_singleton.mpr rfl),
    P.down (P.down h (mem_pair.mpr (Or.inr rfl))) (mem_pair.mpr (Or.inr rfl))⟩

include P in
theorem long_iff {p : R} (hp : code e p ∈ M) (n : ℕ) :
    Long M (digit n) (code e p) ↔ n < p.b.s.len := by
  obtain ⟨ha,hb⟩ := parts P hp
  obtain ⟨hw,ht⟩ := parts P hb
  constructor
  · rintro ⟨_,_,_,_,_,_,eq,k⟩
    rw [← (pair_inj.mp (pair_inj.mp eq).2).1] at k
    exact (width_iff _ _).mp k
  · exact fun k => ⟨_,ha,_,hw,_,ht,rfl,(width_iff _ _).mpr k⟩

include P in
theorem commit_iff {p : R} (hp : code e p ∈ M) (x : C) :
    Commit M (tape x) (code e p) ↔ x ∈ p.b.H := by
  obtain ⟨ha,hb⟩ := parts P hp
  obtain ⟨hw,ht⟩ := parts P hb
  obtain ⟨hs,hh⟩ := parts P ht
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,eq,k⟩
    rw [← (pair_inj.mp (pair_inj.mp (pair_inj.mp eq).2).2).2] at k
    exact (holds_iff _ _).mp k
  · exact fun k => ⟨_,ha,_,hw,_,hs,_,hh,rfl,(holds_iff _ _).mpr k⟩

include P in
theorem proj_iff {p : R} (hp : code e p ∈ M) (d : Z) :
    Proj M d (code e p) ↔ graph p.a ∈ d := by
  obtain ⟨ha,hb⟩ := parts P hp
  constructor
  · rintro ⟨_,_,_,_,eq,k⟩
    rw [(pair_inj.mp eq).1]
    exact k
  · exact fun k => ⟨_,ha,_,hb,rfl,k⟩

theorem split_iff {p q : R} (hp : p ∈ S.pool) (hq : q ∈ S.pool) :
    Split (carrier e S) (order e S) (code e p) (code e q) ↔ q ∈ S.Decide p := by
  unfold Split
  rw [order_iff e hq hp]
  apply or_congr Iff.rfl
  apply not_congr
  constructor
  · rintro ⟨z,hz,a,b⟩
    obtain ⟨u,rfl⟩ := mem_range.mp hz
    exact ⟨u.val,u.property,(order_iff e u.property hq).mp a,(order_iff e u.property hp).mp b⟩
  · rintro ⟨u,hu,a,b⟩
    exact ⟨_,in_carrier e hu,(order_iff e hu hq).mpr a,(order_iff e hu hp).mpr b⟩

variable {e P} {hc : carrier e S ∈ M} {ho : order e S ∈ M}
  {G : Set (poset e P hc ho).Conditions}

def liftFilter {hc : carrier e S ∈ M} {ho : order e S ∈ M}
    (G : Set (poset e P hc ho).Conditions) : Set R :=
  {p | ∃ h : p ∈ S.pool, (⟨code e p, in_carrier e h⟩ : (poset e P hc ho).Conditions) ∈ G}

theorem meet_cut (hg : Generic (poset e P hc ho) G)
    {φ : Z → Prop} {D : Set R} (hs : DecisionFormula.Separate M (carrier e S) φ)
    (he : ∀ p ∈ S.pool, φ (code e p) ↔ p ∈ D) (hd : S.Dense D) :
    ∃ p ∈ liftFilter G, p ∈ D := by
  obtain ⟨d,hm,hd'⟩ := hs
  have sub : d ⊆ carrier e S := fun {z} h => ((hd' z (P.down hm h)).mp h).1
  have dense : ∀ p : (poset e P hc ho).Conditions,
      ∃ q : (poset e P hc ho).Conditions, (poset e P hc ho).le q p ∧ q.val ∈ d := by
    rintro ⟨_,h⟩
    obtain ⟨p,rfl⟩ := mem_range.mp h
    obtain ⟨q,hq,a,b⟩ := hd _ p.property
    exact ⟨⟨_,in_carrier e hq⟩,(order_iff e hq p.property).mpr a,
      (hd' _ (P.down hc (in_carrier e hq))).mpr ⟨in_carrier e hq,(he _ hq).mpr b⟩⟩
  obtain ⟨⟨z,hz⟩,hG,hdz⟩ := hg.meets hm sub dense
  obtain ⟨p,rfl⟩ := mem_range.mp hz
  exact ⟨_,⟨p.property,hG⟩,(he _ p.property).mp
    ((hd' _ (P.down hc (in_carrier e p.property))).mp hdz).2⟩

theorem tape_mem_of_old (P : InternalForcing M) (hc : carrier e S ∈ M)
    {x : C} (hx : S.Old x) : tape x ∈ M := by
  obtain ⟨a,ha,hx⟩ := hx
  let p : R := ⟨a,⟨⟨0,fun i h => (Nat.not_lt_zero i h).elim⟩,∅⟩,by simp⟩
  have k : graph a ∈ M := (parts P (P.down hc (in_carrier e (show p ∈ S.pool from ha)))).1
  cases h : a.val x with
  | none => exact (hx h).elim
  | some y => exact (parts P (P.down k (mem_graph.mpr h))).1

theorem generic_meets (B : ModelsGround M) (H : ModelsCuts M) (ωM : omegaSet ∈ M)
    (hg : Generic (poset e P hc ho) G) : S.Meets (liftFilter G) := by
  have sep := cuts P B H
  constructor
  · exact fun _ h => h.choose
  · rintro p q ⟨hp,k⟩ ⟨hq,l⟩
    obtain ⟨⟨_,ht⟩,htG,a,b⟩ := hg.directed k l
    obtain ⟨t,rfl⟩ := mem_range.mp ht
    exact ⟨_, ⟨t.property,htG⟩,(order_iff e t.property hp).mp a,(order_iff e t.property hq).mp b⟩
  · rintro p q ⟨hp,k⟩ hq a
    exact ⟨hq,hg.upward k ((order_iff e hp hq).mpr a)⟩
  · intro n
    exact meet_cut hg (sep.long _ hc _ (P.down ωM (mem_omegaSet n)))
      (fun _ hp => long_iff e P (P.down hc (in_carrier e hp)) n) (S.long_dense n)
  · intro x hx
    exact meet_cut hg (sep.commit _ hc _ (tape_mem_of_old P hc hx))
      (fun _ hp => commit_iff e P (P.down hc (in_carrier e hp)) x) (S.commit_dense hx)
  · intro p hp
    exact meet_cut hg (sep.split _ hc _ ho _ (P.down hc (in_carrier e hp)))
      (fun _ hq => split_iff e hp hq) (S.decide_dense p)
