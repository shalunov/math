import CohenQuotientSeparation16410

/-! Every ordinary Cohen filter in the printed API already meets the
extra coded first-order tests needed for the same concrete name quotient.
This does not choose a replacement filter or use countability. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000

namespace IU16410.CohenRealization.BinaryNames
open IU11121.Forcing ZFCModel
variable {V : ZFCModel.{0}} {P : V.obj}

private def GroundDecision (V : ZFCModel.{0}) (P d p : V.obj) : Prop :=
  V.mem p d ∨ ∀ q, Below V P q p → ¬ V.mem q d

/-- Every actual filter meets the ground-coded dense decision test for
each old set, even when the set does not itself consist of conditions. -/
theorem decide_ground_for_cohen (hP : ∀ q, V.mem q P ↔ V.AddCondition q)
    (F : GenericFilter V) (d : V.obj) :
    ∃ p, F.holds p ∧ DecidesAt (addOrder V) (fun q => V.mem q d) p := by
  have code : V.D (fun s => GroundDecision V (s 1) (s 2) (s 0)) := by
    unfold GroundDecision
    apply D.either (D.atom V 0 2)
    apply D.every
    exact (dBelow V 2 0 1).imp (D.atom V 0 3).neg
  obtain ⟨K,hK⟩ := V.cut P (push P (V.env d)) _ code
  have read (p) : V.mem p K ↔ V.mem p P ∧ GroundDecision V P d p := hK p
  have dense : V.Dense K := by
    refine ⟨fun p hp => (hP p).mp ((read p).mp hp).1,?_⟩
    intro p pvalid
    have pP := (hP _).mpr pvalid
    by_cases ex : ∃ q, Below V P q p ∧ V.mem q d
    · obtain ⟨q,l,e⟩ := ex
      exact ⟨q,(read _).mpr ⟨l.1,.inl e⟩,l.2.2⟩
    · exact ⟨p,(read _).mpr ⟨pP,.inr (fun q l e => ex ⟨q,l,e⟩)⟩,fun _ hz => hz⟩
  obtain ⟨p,hKp,hFp⟩ := F.meets K dense
  refine ⟨p,hFp,?_⟩
  rcases ((read p).mp hKp).2 with yes|no
  · exact .inl yes
  · exact .inr fun q l => no q ((below_iff hP q p).mpr l)

private theorem decide_via_set (hP : ∀ q, V.mem q P ↔ V.AddCondition q)
    (F : GenericFilter V) {R : V.obj → Prop} (d : V.obj)
    (rep : ∀ p, V.AddCondition p → (V.mem p d ↔ R p)) :
    ∃ p, F.holds p ∧ DecidesAt (addOrder V) R p := by
  obtain ⟨p,hp,yes|no⟩ := decide_ground_for_cohen hP F d
  · exact ⟨p,hp,.inl ((rep p (F.condition p hp)).mp yes)⟩
  · exact ⟨p,hp,.inr (fun q l rq => no q l ((rep q l.1).mpr rq))⟩

private def CodedBad (V : ZFCModel.{0}) (P : V.obj) (s : Nat → V.obj) (φ : Formula) (p : V.obj) : Prop :=
  ∃ x, ∀ q, Below V P q p → ¬CodeForces V P (push x s) φ q

private theorem dBad (V : ZFCModel.{0}) (φ : Formula) :
    V.D (fun s => CodedBad V (s 1) (fun i => s (i+2)) φ (s 0)) := by
  unfold CodedBad
  apply D.some
  apply D.every
  apply D.imp (dBelow V 3 0 2)
  apply D.neg
  apply (dCodeForces V φ 3 0 (fun | 0 => 1 | i+1 => i+4)).congr
  intro e
  have eq : (fun i => e ((fun | 0 => 1 | j+1 => j+4) i)) = push (e 1) (fun i => e (i+4)) := by
    funext i
    cases i <;> rfl
  rw [eq]

private theorem codedBad_iff (cover : TransitiveCover V)
    (hP : ∀ q, V.mem q P ↔ V.AddCondition q) (s : Nat → V.obj) (φ : Formula) (p : V.obj) :
    CodedBad V P s φ p ↔ Bad (addOrder V) s φ p := by
  unfold CodedBad Bad Misses
  apply exists_congr
  intro x
  constructor
  · intro h q l f
    exact h q ((below_iff hP q p).mpr l) ((codeForces_iff cover hP φ (push x s) l.1).mpr f)
  · intro h q l c
    have f := (below_iff hP q p).mp l
    exact h q f ((codeForces_iff cover hP φ (push x s) f.1).mp c)

/-- The very same filter already supplied in the original GenericFilter
API is rich enough for the concrete name quotient and its truth lemma.
The only independent input is the already known transitive ground cover. -/
theorem ordinary_cohen_filter_is_truth_ready (cover : TransitiveCover V) (F : GenericFilter V) :
    GenericOnAdd F := by
  obtain ⟨P,hP⟩ := V.poset
  refine ⟨F.nonempty,F.condition,?_,?_,decide_ground_for_cohen hP F,?_,?_⟩
  · intro p hp q l
    exact F.weaker p q hp l.2.1 l.2.2
  · intro p hp q hq
    obtain ⟨r,hr,rp,rq⟩ := F.directed p q hp hq
    exact ⟨r,hr,⟨F.condition r hr,F.condition p hp,rp⟩,⟨F.condition r hr,F.condition q hq,rq⟩⟩
  · intro s φ
    obtain ⟨D,hD⟩ := V.cut P (push P s) _ (dCodeForces V φ 1 0 (fun i => i+2))
    refine decide_via_set hP F D (fun p hp => ?_)
    have hs : V.mem p D ↔ V.mem p P ∧ CodeForces V P s φ p := hD p
    exact hs.trans ((and_iff_right ((hP p).mpr hp)).trans (codeForces_iff cover hP φ s hp))
  · intro s φ
    obtain ⟨D,hD⟩ := V.cut P (push P s) _ (dBad V φ)
    refine decide_via_set hP F D (fun p hp => ?_)
    have hs : V.mem p D ↔ V.mem p P ∧ CodedBad V P s φ p := hD p
    exact hs.trans ((and_iff_right ((hP p).mpr hp)).trans (codedBad_iff cover hP s φ p))

end IU16410.CohenRealization.BinaryNames

#print axioms IU16410.CohenRealization.BinaryNames.decide_ground_for_cohen
#print axioms IU16410.CohenRealization.BinaryNames.ordinary_cohen_filter_is_truth_ready
