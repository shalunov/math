import IU4101InternalVirtualMask
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101CodedForce
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def RowsRegular (P G A X : V) : Prop :=
  ∀ x : V, x ∈ A → ∀ p : V, val X x p ↔ p ∈ P ∧ ∀ q : V, q ∈ P → Below G q p →
    ∃ r : V, r ∈ P ∧ Below G r q ∧ val X x r

def RowsNeg (P G A X NX : V) : Prop :=
  ∀ x : V, x ∈ A → ∀ p : V, val NX x p ↔ p ∈ P ∧ ∀ q : V, q ∈ P → Below G q p →
    ¬ val X x q

theorem cross_rectangle_ground_name (H : ZF V)
    {P Q G J A X NX Y NY p₀ q₀ : V}
    (fp : Frame P G) (fq : Frame Q J) (hp : p₀ ∈ P) (hq : q₀ ∈ Q)
    (rx : RowsRegular P G A X) (ry : RowsRegular Q J A Y)
    (nx : RowsNeg P G A X NX) (ny : RowsNeg Q J A Y NY)
    (cross : ∀ x p q : V, x ∈ A → Below G p p₀ → Below J q q₀ →
      (val X x p → val NY x q → False) ∧
      (val NX x p → val Y x q → False)) :
    ∃ D : V, sub D A ∧ ∀ x : V, x ∈ A →
      (∀ p : V, p ∈ P → Below G p p₀ →
        (val X x p ↔ x ∈ D) ∧ (val NX x p ↔ x ∉ D)) ∧
      (∀ q : V, q ∈ Q → Below J q q₀ →
        (val Y x q ↔ x ∈ D) ∧ (val NY x q ↔ x ∉ D)) := by
  classical
  obtain ⟨D,hD⟩ := sep H A (fun x => ∃ p : V, Below G p p₀ ∧ val X x p)
    (ex (both (valF 2 0 3) (valF 4 1 0))) (push G (push p₀ fun _ => X))
    (by intros; simp only [Below,exS,andS,valS,push])
  refine ⟨D,fun x xd => ((hD x).mp xd).1,?_⟩
  intro x xa
  by_cases d : x ∈ D
  · obtain ⟨_,p,pb,px⟩ := (hD x).mp d
    have allY (q : V) (qq : q ∈ Q) (qb : Below J q q₀) : val Y x q := by
      refine (ry x xa q).mpr ⟨qq,fun r rq rb => ?_⟩
      apply Classical.byContradiction
      intro empty
      have rn := (ny x xa r).mpr ⟨rq,fun t tq tr ty => empty ⟨t,tq,tr,ty⟩⟩
      exact (cross x p r xa pb (fq.2 r q q₀ rq qq hq rb qb)).1 px rn
    have allX (p : V) (pp : p ∈ P) (pb : Below G p p₀) : val X x p := by
      refine (rx x xa p).mpr ⟨pp,fun r rp rb => ?_⟩
      apply Classical.byContradiction
      intro empty
      have rn := (nx x xa r).mpr ⟨rp,fun t tp tr tx => empty ⟨t,tp,tr,tx⟩⟩
      exact (cross x r q₀ xa (fp.2 r p p₀ rp pp hp rb pb) (fq.1 q₀ hq)).2 rn
        (allY q₀ hq (fq.1 q₀ hq))
    constructor
    · intro p pp pb
      refine ⟨⟨fun _ => d,fun _ => allX p pp pb⟩,?_⟩
      exact ⟨fun n _ => ((nx x xa p).mp n).2 p pp (fp.1 p pp) (allX p pp pb),
        fun h => (h d).elim⟩
    · intro q qq qb
      refine ⟨⟨fun _ => d,fun _ => allY q qq qb⟩,?_⟩
      exact ⟨fun n _ => ((ny x xa q).mp n).2 q qq (fq.1 q qq) (allY q qq qb),
        fun h => (h d).elim⟩
  · have noneX (p : V) (pb : Below G p p₀) : ¬ val X x p :=
      fun px => d ((hD x).mpr ⟨xa,p,pb,px⟩)
    have allN (p : V) (pp : p ∈ P) (pb : Below G p p₀) : val NX x p :=
      (nx x xa p).mpr ⟨pp,fun r rp rb => noneX r (fp.2 r p p₀ rp pp hp rb pb)⟩
    have noneY (q : V) (qb : Below J q q₀) : ¬ val Y x q :=
      (cross x p₀ q xa (fp.1 p₀ hp) qb).2 (allN p₀ hp (fp.1 p₀ hp))
    constructor
    · intro p pp pb
      exact ⟨⟨fun h => (noneX p pb h).elim,fun h => (d h).elim⟩,
        ⟨fun _ => d,fun _ => allN p pp pb⟩⟩
    · intro q qq qb
      exact ⟨⟨fun h => (noneY q qb h).elim,fun h => (d h).elim⟩,
        ⟨fun _ => d,fun _ => (ny x xa q).mpr
          ⟨qq,fun r rq rb => noneY r (fq.2 r q q₀ rq qq hq rb qb)⟩⟩⟩

end IU4101CodedForce
