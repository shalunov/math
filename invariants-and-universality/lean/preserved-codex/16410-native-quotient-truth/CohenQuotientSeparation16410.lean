import CohenForcingDefinable16410

/-! Actual Separation schema for the same Cohen name quotient, including
unbounded formulas in the original syntax. The new name is a definable
ground subset of child names times the actual Cohen conditions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000

namespace IU16410.CohenRealization.BinaryNames
open IU11121.Forcing ZFCModel
variable {V : ZFCModel.{0}}

def SeparationEntry (V : ZFCModel.{0}) (P a u p : V.obj) (φ : Formula) (s : Nat → V.obj) : Prop :=
  Reads V P p u a ∧ CodeForces V P (push u s) φ p

/-- An actual ground name for the cut. It needs no set of all externally
represented objects and no assumed satisfaction of Separation. -/
theorem cohen_separation_name (V : ZFCModel.{0}) (P a : V.obj) (φ : Formula) (s : Nat → V.obj) :
    ∃ n, ∀ u p, V.atPair n u p ↔ SeparationEntry V P a u p φ s := by
  let par := push P (push a s)
  have eqCode :
      V.D (fun e => CodeForces V (e 5) (push (e 0) fun i => e (i+7)) φ (e 1)) := by
    apply (dCodeForces V φ 5 1 (fun | 0 => 0 | i+1 => i+7)).congr
    intro e
    have eq : (fun i => e ((fun | 0 => 0 | j+1 => j+7) i)) = push (e 0) (fun i => e (i+7)) := by
      funext i
      cases i <;> rfl
    rw [eq]
  exact bounded_name V (childBound V a) P par
    (fun e => SeparationEntry V (e 2) (e 3) (e 0) (e 1) φ (fun i => e (i+4)))
    ((dReads V 5 1 0 6).both eqCode) (fun _ _ h => by
      obtain ⟨t,pt,et⟩ := h.1
      exact ⟨childBound_has et,pt.1⟩)

private theorem pushed_names {F : GenericFilter V} (g : GenericOnAdd F) (u : V.obj) (s : Nat → V.obj) :
    g.name ∘ push u s = push (g.name u) (g.name ∘ s) := by
  funext i
  cases i <;> rfl

theorem cohen_separation_named (cover : TransitiveCover V) {F : GenericFilter V}
    (g : GenericOnAdd F) (φ : Formula) (s : Nat → V.obj) (a : V.obj) :
    ∃ b : g.Domain, ∀ z, g.mem z b ↔
      g.mem z (g.name a) ∧ φ.holds g.mem (push z (g.name ∘ s)) := by
  obtain ⟨P,hP⟩ := V.poset
  obtain ⟨n,hn⟩ := cohen_separation_name V P a φ s
  refine ⟨g.name n,fun z => (g.members z n).trans ?_⟩
  constructor
  · rintro ⟨u,p,hp,h,rfl⟩
    obtain ⟨read,holds⟩ := (hn _ _).mp h
    obtain ⟨t,ht,e⟩ := read_weaker hP hp read
    have zmem : g.mem (g.name u) (g.name a) := (g.members _ _).mpr ⟨u,t,ht,e,rfl⟩
    have sat := (truth_by_code cover hP g φ (push u s)).mpr ⟨p,hp,holds⟩
    rw [pushed_names g u s] at sat
    exact ⟨zmem,sat⟩
  · rintro ⟨zmem,sat⟩
    obtain ⟨u,t,ht,h,rfl⟩ := (g.members z a).mp zmem
    rw [← pushed_names g u s] at sat
    obtain ⟨r,hr,force⟩ := (g.truth (push u s) φ).mp sat
    obtain ⟨p,hp,tp,rp⟩ := F.directed t r ht hr
    have actual := F.condition _ hp
    have entry : Reads V P p u a :=
      ⟨t,⟨(hP _).mpr actual,(hP _).mpr (F.condition _ ht),tp⟩,h⟩
    have sub : IU11121.Forcing.Refines (addOrder V) p r :=
      ⟨actual,F.condition _ hr,rp⟩
    have coded := (codeForces_iff cover hP φ (push u s) actual).mpr
      (monotone (addOrder V) (push u s) φ force sub)
    exact ⟨u,p,hp,(hn _ _).mpr ⟨entry,coded⟩,rfl⟩

/-- Literal Separation-schema field for the existing quotient membership
and original Formula.holds, with every quotient parameter assignment.
Only the independent transitive-hull theorem is a premise. -/
theorem cohen_quotient_separation (cover : TransitiveCover V) {F : GenericFilter V}
    (g : GenericOnAdd F) (φ : Formula) (s : Nat → g.Domain) (a : g.Domain) :
    ∃ b : g.Domain, ∀ z, g.mem z b ↔ g.mem z a ∧ φ.holds g.mem (push z s) := by
  have surj (z : g.Domain) : ∃ u : V.obj, g.name u = z :=
    Quotient.inductionOn z (fun u => ⟨u,rfl⟩)
  choose reps rep using fun i : Nat => surj (s i)
  have eq : g.name ∘ reps = s := funext rep
  rw [← eq]
  exact Quotient.inductionOn a (fun u => cohen_separation_named cover g φ reps u)

end IU16410.CohenRealization.BinaryNames

#print axioms IU16410.CohenRealization.BinaryNames.cohen_separation_name
#print axioms IU16410.CohenRealization.BinaryNames.cohen_quotient_separation
