import IU4103Graphs
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101CodedForce
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def Below (G : V) (q p : V) : Prop := val G q p

def Neg (P G U : V) (p : V) : Prop :=
  p ∈ P ∧ ∀ q : V, q ∈ P → Below G q p → q ∉ U

def Regular (P G U : V) : Prop :=
  ∀ p : V, p ∈ U ↔ p ∈ P ∧ ∀ q : V, q ∈ P → Below G q p →
    ∃ r : V, r ∈ P ∧ Below G r q ∧ r ∈ U

def Frame (P G : V) : Prop :=
  (∀ p : V, p ∈ P → Below G p p) ∧
  ∀ r q p : V, r ∈ P → q ∈ P → p ∈ P →
    Below G r q → Below G q p → Below G r p

theorem neg_exists (H : ZF V) (P G U : V) :
    ∃ N : V, ∀ p : V, p ∈ N ↔ Neg P G U p := by
  exact sep H P (fun p => ∀ q : V, q ∈ P → Below G q p → q ∉ U)
    (.all (.imp (.mem 0 2) (.imp (valF 3 0 1) (.imp (.mem 0 4) .bot))))
    (push P (push G fun _ => U)) (by intros; simp only [sat, valS, push, Below])

theorem neg_regular {P G U N : V} (fr : Frame P G)
    (down : ∀ q r : V, q ∈ P → r ∈ P → Below G r q → q ∈ U → r ∈ U)
    (hn : ∀ p, p ∈ N ↔ Neg P G U p) : Regular P G N := by
  intro p
  constructor
  · intro hp
    obtain ⟨hP,hnp⟩ := (hn p).mp hp
    refine ⟨hP,?_⟩
    intro q hq hqp
    exact ⟨q,hq,fr.1 q hq,(hn q).mpr ⟨hq,fun r hr hrq =>
      hnp r hr (fr.2 r q p hr hq hP hrq hqp)⟩⟩
  · rintro ⟨hp,h⟩
    refine (hn p).mpr ⟨hp,?_⟩
    intro q hq hqp qu
    obtain ⟨r,hr,hrq,rn⟩ := h q hq hqp
    have use := ((hn r).mp rn).2
    exact use r hr (fr.1 r hr) (down q r hq hr hrq qu)

theorem neg_downward {P G U N : V} (fr : Frame P G)
    (hn : ∀ p, p ∈ N ↔ Neg P G U p) :
    ∀ q r : V, q ∈ P → r ∈ P → Below G r q → q ∈ N → r ∈ N := by
  intro q r hq hr hrq qn
  exact (hn r).mpr ⟨hr,fun z hz hzr =>
    ((hn q).mp qn).2 z hz (fr.2 z r q hz hr hq hzr hrq)⟩

theorem regular_double_neg {P G U N K : V} (hn : ∀ p, p ∈ N ↔ Neg P G U p)
    (hk : ∀ p, p ∈ K ↔ Neg P G N p) :
    ∀ p, p ∈ K ↔ p ∈ P ∧ ∀ q : V, q ∈ P → Below G q p →
      ∃ r : V, r ∈ P ∧ Below G r q ∧ r ∈ U := by
  classical
  intro p
  constructor
  · intro h
    have hp := (hk p).mp h
    refine ⟨hp.1,fun q hq hqp => ?_⟩
    apply Classical.byContradiction
    intro hnone
    exact hp.2 q hq hqp ((hn q).mpr ⟨hq,fun r hr hrq hu => hnone ⟨r,hr,hrq,hu⟩⟩)
  · rintro ⟨hp,hd⟩
    refine (hk p).mpr ⟨hp,fun q hq hqp qn => ?_⟩
    obtain ⟨r,hr,hrq,ru⟩ := hd q hq hqp
    exact ((hn q).mp qn).2 r hr hrq ru

theorem stable_product_dichotomy {P G U N : V} (reg : Regular P G U) (hn : ∀ p, p ∈ N ↔ Neg P G U p)
    (stable : ∀ p q : V, p ∈ U → q ∈ N → False) :
    (∀ p : V, p ∉ U) ∨ (∀ p : V, p ∈ U ↔ p ∈ P) := by
  classical
  by_cases h : ∃ p : V, p ∈ U
  · obtain ⟨p,pu⟩ := h
    right
    intro q
    refine ⟨fun uq => ((reg q).mp uq).1,fun qp => (reg q).mpr ⟨qp,?_⟩⟩
    intro r rp _
    apply Classical.byContradiction
    intro hr
    exact stable p r pu ((hn r).mpr ⟨rp,fun z zp zr zu => hr ⟨z,zp,zr,zu⟩⟩)
  · exact .inl (fun p pu => h ⟨p,pu⟩)

/-- Positive and negative truth are graphs of a condition and a proposed
ground element. Repeated copies of one name agree in the product, so
these truth values recover an actual set of the same ground model. -/
theorem stable_ground_bounded_name (H : ZF V) (P G A Pos Minus : V)
    (fr : Frame P G)
    (pos : ∀ x : V, x ∈ A → ∀ p : V,
      val Pos x p ↔ p ∈ P ∧ ∀ q : V, q ∈ P → Below G q p →
        ∃ r : V, r ∈ P ∧ Below G r q ∧ val Pos x r)
    (minus : ∀ x : V, x ∈ A → ∀ p : V,
      val Minus x p ↔ p ∈ P ∧ ∀ q : V, q ∈ P → Below G q p → ¬ val Pos x q)
    (stable : ∀ x p q : V, x ∈ A → val Pos x p → val Minus x q → False) :
    ∃ D : V, sub D A ∧ ∀ x : V, x ∈ A →
      (∀ p : V, p ∈ P → (val Pos x p ↔ x ∈ D) ∧
        (val Minus x p ↔ x ∉ D)) := by
  classical
  obtain ⟨D,hD⟩ := sep H A (fun x => ∃ p, val Pos x p)
    (ex (valF 2 1 0)) (fun _ => Pos)
    (by intros; simp only [exS,valS,push])
  refine ⟨D,fun x hx => ((hD x).mp hx).1,?_⟩
  intro x xa p pp
  have equiv : val Pos x p ↔ x ∈ D := by
    refine ⟨fun h => (hD x).mpr ⟨xa,p,h⟩,fun xd => ?_⟩
    obtain ⟨_,z,zp⟩ := (hD x).mp xd
    refine (pos x xa p).mpr ⟨pp,?_⟩
    intro q qp _
    apply Classical.byContradiction
    intro hnone
    exact stable x z q xa zp ((minus x xa q).mpr
      ⟨qp,fun r rp rq rpos => hnone ⟨r,rp,rq,rpos⟩⟩)
  refine ⟨equiv,?_⟩
  constructor
  · intro mp xd
    exact ((minus x xa p).mp mp).2 p pp (fr.1 p pp) (equiv.mpr xd)
  · intro h
    exact (minus x xa p).mpr ⟨pp,fun q _ _ pq =>
      h ((hD x).mpr ⟨xa,q,pq⟩)⟩

end IU4101CodedForce
