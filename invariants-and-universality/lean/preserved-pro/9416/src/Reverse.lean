import LNGraphs
import FreeTwo

noncomputable section
/-!
A uniform binary F₂ orbit coding for a countable family of actual
Borel involutions. No subgroup normal form is needed. The height
marker rules out nonzero-height group translations, and the odd
nonnegative heights read the actual Borel name.
-/

open Set Function MeasureTheory
open scoped Classical
open InvariantsUniversality.SmoothFiber9416

namespace InvariantsUniversality.SmoothFiber9416.SharpUpper

section InvolutionMachine

variable {X : Type*}

def heightShiftPerm : Equiv.Perm (X × ℤ) where
  toFun q := (q.1,q.2+1)
  invFun q := (q.1,q.2-1)
  left_inv _ := by simp
  right_inv _ := by simp

def heightInvolutionPerm (s : ℕ → X → X) (hs : ∀ n, Involutive (s n)) : Equiv.Perm (X × ℤ) where
  toFun q := (s q.2.toNat q.1,q.2)
  invFun q := (s q.2.toNat q.1,q.2)
  left_inv q := Prod.ext (hs q.2.toNat q.1) rfl
  right_inv q := Prod.ext (hs q.2.toNat q.1) rfl

def involutionShiftGenerators (s : ℕ → X → X) (hs : ∀ n, Involutive (s n))
    (i : Fin 2) : Equiv.Perm (X × ℤ) :=
  if i=0 then heightShiftPerm else heightInvolutionPerm s hs

def actualInvolutionHeightAction (s : ℕ → X → X) (hs : ∀ n, Involutive (s n)) :
    FreeTwo →* Equiv.Perm (X × ℤ) :=
  FreeGroup.lift (involutionShiftGenerators s hs)

def heightLetter : FreeTwo := FreeGroup.of 0
def involutionLetter : FreeTwo := FreeGroup.of 1

theorem heightAction_heightLetter (s : ℕ → X → X) (hs : ∀ n, Involutive (s n)) (q : X × ℤ) :
    actualInvolutionHeightAction s hs heightLetter q = (q.1,q.2+1) := by
  simp [actualInvolutionHeightAction,heightLetter,involutionShiftGenerators,heightShiftPerm]

theorem heightAction_heightLetter_inv (s : ℕ → X → X) (hs : ∀ n, Involutive (s n)) (q : X × ℤ) :
    actualInvolutionHeightAction s hs heightLetter⁻¹ q = (q.1,q.2-1) := by
  simp [actualInvolutionHeightAction,heightLetter,involutionShiftGenerators,heightShiftPerm,Equiv.Perm.inv_def]

theorem heightAction_involutionLetter (s : ℕ → X → X) (hs : ∀ n, Involutive (s n)) (q : X × ℤ) :
    actualInvolutionHeightAction s hs involutionLetter q = (s q.2.toNat q.1,q.2) := by
  simp [actualInvolutionHeightAction,involutionLetter,involutionShiftGenerators,heightInvolutionPerm]

theorem heightAction_involutionLetter_inv (s : ℕ → X → X) (hs : ∀ n, Involutive (s n)) (q : X × ℤ) :
    actualInvolutionHeightAction s hs involutionLetter⁻¹ q = (s q.2.toNat q.1,q.2) := by
  simp [actualInvolutionHeightAction,involutionLetter,involutionShiftGenerators,heightInvolutionPerm,Equiv.Perm.inv_def]

theorem heightAction_heightPower (s : ℕ → X → X) (hs : ∀ n, Involutive (s n)) (k : ℤ) :
    ∀ q : X × ℤ, actualInvolutionHeightAction s hs (heightLetter^k) q = (q.1,q.2+k) := by
  induction k using Int.induction_on with
  | zero =>
    intro q
    simp
  | succ k ih =>
    intro q
    rw [zpow_add_one,map_mul,Equiv.Perm.mul_apply,heightAction_heightLetter,ih]
    apply Prod.ext
    · rfl
    · dsimp
      omega
  | pred k ih =>
    intro q
    rw [zpow_sub_one,map_mul,Equiv.Perm.mul_apply,heightAction_heightLetter_inv,ih]
    apply Prod.ext
    · rfl
    · dsimp
      omega

theorem heightAction_actualHeightTranslation (s : ℕ → X → X) (hs : ∀ n, Involutive (s n))
    (g : FreeTwo) : ∃ d : ℤ, ∀ q : X × ℤ, (actualInvolutionHeightAction s hs g q).2 = q.2+d := by
  induction g using FreeGroup.induction_on with
  | one => exact ⟨0,by intro q; simp⟩
  | of i =>
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · refine ⟨1, fun q => ?_⟩
      change (actualInvolutionHeightAction s hs heightLetter q).2 = q.2 + 1
      rw [heightAction_heightLetter]
    · refine ⟨0, fun q => ?_⟩
      change (actualInvolutionHeightAction s hs involutionLetter q).2 = q.2 + 0
      rw [heightAction_involutionLetter, add_zero]
  | inv_of i _ =>
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · refine ⟨-1, fun q => ?_⟩
      change (actualInvolutionHeightAction s hs heightLetter⁻¹ q).2 = q.2 + -1
      calc
        _ = q.2 - 1 := congrArg Prod.snd (heightAction_heightLetter_inv s hs q)
        _ = _ := sub_eq_add_neg _ _
    · refine ⟨0, fun q => ?_⟩
      change (actualInvolutionHeightAction s hs involutionLetter⁻¹ q).2 = q.2 + 0
      rw [heightAction_involutionLetter_inv, add_zero]
  | mul g h hg hh =>
    obtain ⟨a,ha⟩ := hg
    obtain ⟨b,hb⟩ := hh
    exact ⟨b+a,fun q => by rw [map_mul,Equiv.Perm.mul_apply,ha,hb,add_assoc]⟩

theorem heightAction_involutionAt (s : ℕ → X → X) (hs : ∀ n, Involutive (s n)) (n : ℕ) (x : X) :
    actualInvolutionHeightAction s hs
      (heightLetter^(-(n : ℤ)) * involutionLetter * heightLetter^(n : ℤ)) (x,0) = (s n x,0) := by
  rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,heightAction_heightPower,
    heightAction_involutionLetter,heightAction_heightPower]
  simp

theorem heightAction_first_preserves (s : ℕ → X → X) (hs : ∀ n, Involutive (s n))
    (E : X → X → Prop) (reflE : ∀ x, E x x) (transE : ∀ ⦃x y z⦄, E x y → E y z → E x z) (hE : ∀ x n, E x (s n x))
    (g : FreeTwo) : ∀ q, E q.1 (actualInvolutionHeightAction s hs g q).1 := by
  induction g using FreeGroup.induction_on with
  | one => intro q; simpa using reflE q.1
  | of i =>
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · intro q
      rw [show FreeGroup.of (0 : Fin 2) = heightLetter from rfl,heightAction_heightLetter]
      exact reflE _
    · intro q
      rw [show FreeGroup.of (1 : Fin 2) = involutionLetter from rfl,heightAction_involutionLetter]
      exact hE _ _
  | inv_of i _ =>
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · intro q
      rw [show FreeGroup.of (0 : Fin 2) = heightLetter from rfl,heightAction_heightLetter_inv]
      exact reflE _
    · intro q
      rw [show FreeGroup.of (1 : Fin 2) = involutionLetter from rfl,heightAction_involutionLetter_inv]
      exact hE _ _
  | mul g h hg hh =>
    intro q
    rw [map_mul,Equiv.Perm.mul_apply]
    exact transE (hh q) (hg _)

def actualHeightBitObservation (code : X → ℕ → Bool) (q : X × ℤ) : Bool :=
  if q.2<0 then true else if q.2%2=0 then false else code q.1 ((q.2/2).toNat)

theorem actualHeightBitObservation_neg (code : X → ℕ → Bool) (x : X) (k : ℤ) (hk : k<0) :
    actualHeightBitObservation code (x,k) = true := by simp [actualHeightBitObservation,hk]

theorem actualHeightBitObservation_zero (code : X → ℕ → Bool) (x : X) :
    actualHeightBitObservation code (x,0) = false := by simp [actualHeightBitObservation]

theorem actualHeightBitObservation_odd (code : X → ℕ → Bool) (x : X) (n : ℕ) :
    actualHeightBitObservation code (x, 2*(n : ℤ)+1) = code x n := by
  have hN : ¬ (2*(n : ℤ)+1)<0 := by omega
  have hD : (2*(n : ℤ)+1)/2 = (n : ℤ) := by omega
  simp [actualHeightBitObservation,hN,hD]

def literalBinaryShiftName (s : ℕ → X → X) (hs : ∀ n, Involutive (s n)) (code : X → ℕ → Bool)
    (x : X) : FreeTwoNames :=
  fun g => actualHeightBitObservation code (actualInvolutionHeightAction s hs g⁻¹ (x,0))

theorem literalBinaryShiftName_shift_identity (s : ℕ → X → X) (hs : ∀ n, Involutive (s n))
    (c : X → ℕ → Bool) (x y : X) (g : FreeTwo)
    (h : actualInvolutionHeightAction s hs g⁻¹ (x,0) = (y,0)) :
    freeTwoLeftInput g (literalBinaryShiftName s hs c x) = literalBinaryShiftName s hs c y := by
  funext k
  simp only [freeTwoLeftInput,literalBinaryShiftName,mul_inv_rev,map_mul,Equiv.Perm.mul_apply,h]

theorem literalBinaryShiftName_related_each (s : ℕ → X → X) (hs : ∀ n, Involutive (s n))
    (c : X → ℕ → Bool) (x : X) (n : ℕ) :
    freeTwoShiftOrbit (literalBinaryShiftName s hs c x) (literalBinaryShiftName s hs c (s n x)) := by
  let h : FreeTwo := heightLetter^(-(n : ℤ)) * involutionLetter * heightLetter^(n : ℤ)
  refine ⟨h⁻¹,literalBinaryShiftName_shift_identity s hs c x (s n x) h⁻¹ ?_⟩
  simpa only [inv_inv,h] using heightAction_involutionAt s hs n x

theorem literalBinaryShiftName_reflects (s : ℕ → X → X) (hs : ∀ n, Involutive (s n))
    (c : X → ℕ → Bool) (hc : Injective c)
    (E : X → X → Prop) (he : Equivalence E) (hE : ∀ x n, E x (s n x)) (x y : X)
    (h : freeTwoShiftOrbit (literalBinaryShiftName s hs c x) (literalBinaryShiftName s hs c y)) : E x y := by
  obtain ⟨g,hg⟩ := h
  let q := actualInvolutionHeightAction s hs g⁻¹ (x,0)
  have htest (k : ℤ) : actualHeightBitObservation c (q.1,q.2+k) = actualHeightBitObservation c (y,k) := by
    have h := congrFun hg ((heightLetter^k)⁻¹)
    simpa only [freeTwoLeftInput,literalBinaryShiftName,mul_inv_rev,inv_inv,map_mul,
      Equiv.Perm.mul_apply,heightAction_heightPower,zero_add,q] using h
  have hz : q.2=0 := by
    by_contra hN
    rcases lt_or_gt_of_ne hN with hl|hh
    · have hb : true = false := by
        simpa only [add_zero,actualHeightBitObservation_neg c q.1 q.2 hl,
          actualHeightBitObservation_zero] using htest 0
      exact Bool.noConfusion hb
    · have hk : -q.2 < 0 := by omega
      have hb : false = true := by
        simpa only [add_neg_cancel,actualHeightBitObservation_zero,
          actualHeightBitObservation_neg c y _ hk] using htest (-q.2)
      exact Bool.noConfusion hb
  have hname : c q.1 = c y := by
    funext n
    simpa only [hz,zero_add,actualHeightBitObservation_odd] using htest (2*(n : ℤ)+1)
  have hq : q.1 = y := hc hname
  exact hq ▸ heightAction_first_preserves s hs E he.refl
    (fun ⦃_ _ _⦄ hxy hyz => he.trans hxy hyz) hE g⁻¹ (x,0)

end InvolutionMachine

end InvariantsUniversality.SmoothFiber9416.SharpUpper

#print axioms InvariantsUniversality.SmoothFiber9416.SharpUpper.literalBinaryShiftName_reflects
#print axioms InvariantsUniversality.SmoothFiber9416.SharpUpper.literalBinaryShiftName_related_each

/-!
Measurable docking for the actual F₂ height marker from a fixed
sequence of Borel involutions. The recognition and reflection rule is
the one in NativeBinaryF2HeightMarkerInvolutionReduction, unchanged.
-/

open Set Function MeasureTheory
open scoped Classical
open InvariantsUniversality.SmoothFiber9416

namespace InvariantsUniversality.SmoothFiber9416.SharpUpper

variable {X : Type*} [MeasurableSpace X]

theorem heightShiftPerm_measurable : Measurable (heightShiftPerm (X := X)) :=
  measurable_fst.prodMk ((measurable_of_countable (fun k : ℤ => k+1)).comp measurable_snd)

theorem heightShiftPerm_inv_measurable : Measurable (⇑((heightShiftPerm (X := X))⁻¹ : Equiv.Perm (X × ℤ))) :=
  measurable_fst.prodMk ((measurable_of_countable (fun k : ℤ => k-1)).comp measurable_snd)

theorem heightInvolutionPerm_measurable (s : ℕ → X → X) (hs : ∀ n, Involutive (s n))
    (hm : ∀ n, Measurable (s n)) : Measurable (heightInvolutionPerm s hs) := by
  have h : Measurable (fun q : X × ℤ => s q.2.toNat q.1) := by
    intro B hB
    rw [show (fun q : X × ℤ => s q.2.toNat q.1) ⁻¹' B =
        ⋃ k : ℤ, Prod.snd ⁻¹' {k} ∩ (s k.toNat ∘ Prod.fst) ⁻¹' B from by
          ext p
          simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff,Function.comp_apply]
          exact ⟨fun h => ⟨p.2,rfl,h⟩,fun ⟨k,hk,h⟩ => hk.symm ▸ h⟩]
    exact MeasurableSet.iUnion fun k =>
      ((measurableSet_singleton k).preimage measurable_snd).inter
        (hB.preimage ((hm k.toNat).comp measurable_fst))
  exact h.prodMk measurable_snd

theorem actualInvolutionHeightAction_measurable (s : ℕ → X → X) (hs : ∀ n, Involutive (s n))
    (hm : ∀ n, Measurable (s n)) (a : FreeTwo) :
    Measurable (actualInvolutionHeightAction s hs a) := by
  induction a using FreeGroup.induction_on with
  | one => simpa only [map_one,Equiv.Perm.coe_one] using (measurable_id : Measurable (id : X×ℤ → X×ℤ))
  | of i =>
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · change Measurable (actualInvolutionHeightAction s hs heightLetter)
      change Measurable (fun q : X × ℤ => actualInvolutionHeightAction s hs heightLetter q)
      simp only [heightAction_heightLetter]
      exact measurable_fst.prodMk ((measurable_of_countable (fun k : ℤ => k+1)).comp measurable_snd)
    · change Measurable (actualInvolutionHeightAction s hs involutionLetter)
      change Measurable (fun q : X × ℤ => actualInvolutionHeightAction s hs involutionLetter q)
      simp only [heightAction_involutionLetter]
      exact heightInvolutionPerm_measurable s hs hm
  | inv_of i _ =>
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · change Measurable (actualInvolutionHeightAction s hs heightLetter⁻¹)
      change Measurable (fun q : X × ℤ => actualInvolutionHeightAction s hs heightLetter⁻¹ q)
      simp only [heightAction_heightLetter_inv]
      exact measurable_fst.prodMk ((measurable_of_countable (fun k : ℤ => k-1)).comp measurable_snd)
    · change Measurable (actualInvolutionHeightAction s hs involutionLetter⁻¹)
      change Measurable (fun q : X × ℤ => actualInvolutionHeightAction s hs involutionLetter⁻¹ q)
      simp only [heightAction_involutionLetter_inv]
      exact heightInvolutionPerm_measurable s hs hm
  | mul a b ha hb =>
    simpa only [map_mul,Equiv.Perm.coe_mul] using ha.comp hb

theorem actualHeightBitObservation_measurable (code : X → ℕ → Bool)
    (hCode : Measurable code) : Measurable (actualHeightBitObservation code) := by
  have h : Measurable (fun q : X × ℤ => code q.1 ((q.2/2).toNat)) := by
    intro B hB
    rw [show (fun q : X × ℤ => code q.1 ((q.2/2).toNat)) ⁻¹' B =
      ⋃ k : ℤ, Prod.snd ⁻¹' {k} ∩ ((fun x : X => code x ((k/2).toNat)) ∘ Prod.fst) ⁻¹' B from by
        ext p
        simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff,Function.comp_apply]
        exact ⟨fun h => ⟨p.2,rfl,h⟩,fun ⟨k,hk,h⟩ => hk.symm ▸ h⟩]
    exact MeasurableSet.iUnion fun k =>
      ((measurableSet_singleton k).preimage measurable_snd).inter
        (hB.preimage (((measurable_pi_apply _).comp hCode).comp measurable_fst))
  have hn : MeasurableSet {q : X × ℤ | q.2<0} := (Set.to_countable {k : ℤ | k<0}).measurableSet.preimage measurable_snd
  have hz : MeasurableSet {q : X × ℤ | q.2%2=0} :=
    (Set.to_countable {k : ℤ | k%2=0}).measurableSet.preimage measurable_snd
  exact Measurable.ite hn measurable_const (Measurable.ite hz measurable_const h)

theorem literalBinaryShiftName_measurable (s : ℕ → X → X) (hs : ∀ n, Involutive (s n))
    (hm : ∀ n, Measurable (s n)) (c : X → ℕ → Bool) (hC : Measurable c) :
    Measurable (literalBinaryShiftName s hs c) := by
  apply measurable_pi_iff.mpr
  intro g
  exact (actualHeightBitObservation_measurable c hC).comp
    ((actualInvolutionHeightAction_measurable s hs hm g⁻¹).comp (measurable_id.prodMk measurable_const))

def actualInvolutionWalk (s : ℕ → X → X) : List ℕ → X → X
  | [],x => x
  | n::w,x => actualInvolutionWalk s w (s n x)

omit [MeasurableSpace X] in
theorem literalBinaryShiftName_respectsWalk (s : ℕ → X → X) (hs : ∀ n, Involutive (s n))
    (c : X → ℕ → Bool) (w : List ℕ) (x : X) :
    freeTwoShiftOrbit (literalBinaryShiftName s hs c x)
      (literalBinaryShiftName s hs c (actualInvolutionWalk s w x)) := by
  induction w generalizing x with
  | nil => exact freeTwoShiftOrbit_equivalence.refl _
  | cons n w ih =>
    exact freeTwoShiftOrbit_equivalence.trans (literalBinaryShiftName_related_each s hs c x n) (ih (s n x))

theorem actualCBER_to_binary_F2_of_its_involutions (s : ℕ → X → X) (hs : ∀ n, Involutive (s n))
    (hm : ∀ n, Measurable (s n)) (c : X → ℕ → Bool) (hC : Measurable c) (hi : Injective c)
    (E : X → X → Prop) (hE : Equivalence E) (hS : ∀ x n, E x (s n x))
    (hReach : ∀ x y, E x y → ∃ w, actualInvolutionWalk s w x = y) :
    ∃ g : X → FreeTwoNames, Measurable g ∧ ∀ x y, E x y ↔ freeTwoShiftOrbit (g x) (g y) := by
  refine ⟨literalBinaryShiftName s hs c,literalBinaryShiftName_measurable s hs hm c hC,fun x y => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨w,rfl⟩ := hReach x y h
    exact literalBinaryShiftName_respectsWalk s hs c w x
  · exact literalBinaryShiftName_reflects s hs c hi E hE hS x y

end InvariantsUniversality.SmoothFiber9416.SharpUpper

#print axioms InvariantsUniversality.SmoothFiber9416.SharpUpper.actualCBER_to_binary_F2_of_its_involutions

/-!
Narrow source-only LN gate for §9.4.16. Only the actual two-projection
graph split and its measurable involutions, with a concrete full
two-point related-domain fixture. No physical arithmetic interpreter,
Borel determinacy, generic fusion, F2 height machine or numbered
counterexample proposition is imported or inferred by this gate.
-/

/-!
Actual Borel involution from one Borel edge graph with both coordinate
projections injective and disjoint projected domains. Choices occur
only inside the uniquely named graph fiber and introduce no
non-Borel selector.
-/

open Set Function MeasureTheory
open scoped Classical

namespace InvariantsUniversality.SmoothFiber9416.SharpUpper

section BorelEdgeFlip

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

def partialEdgeForward (D : Set (X × X)) (x : X) : X :=
  if h : ∃ y, (x,y) ∈ D then Classical.choose h else x

def partialEdgeBackward (D : Set (X × X)) (y : X) : X :=
  if h : ∃ x, (x,y) ∈ D then Classical.choose h else y

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem edge_fst_member {D : Set (X × X)} {x : X} :
    x ∈ Prod.fst '' D ↔ ∃ y, (x,y) ∈ D := by
  constructor
  · rintro ⟨⟨a,b⟩,hab,rfl⟩
    exact ⟨b,hab⟩
  · rintro ⟨b,hab⟩
    exact ⟨(x,b),hab,rfl⟩

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem edge_snd_member {D : Set (X × X)} {y : X} :
    y ∈ Prod.snd '' D ↔ ∃ x, (x,y) ∈ D := by
  constructor
  · rintro ⟨⟨a,b⟩,hab,rfl⟩
    exact ⟨a,hab⟩
  · rintro ⟨a,hab⟩
    exact ⟨(a,y),hab,rfl⟩

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem partialEdgeForward_reads {D : Set (X × X)} (hi : InjOn Prod.fst D) {x y : X} (h : (x,y) ∈ D) :
    partialEdgeForward D x = y := by
  let hex : ∃ z, (x,z) ∈ D := ⟨y,h⟩
  rw [partialEdgeForward,dite_eq_left hex]
  exact congrArg Prod.snd (hi (Classical.choose_spec hex) h rfl)

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem partialEdgeBackward_reads {D : Set (X × X)} (hi : InjOn Prod.snd D) {x y : X} (h : (x,y) ∈ D) :
    partialEdgeBackward D y = x := by
  let hex : ∃ z, (z,y) ∈ D := ⟨x,h⟩
  rw [partialEdgeBackward,dite_eq_left hex]
  exact congrArg Prod.fst (hi (Classical.choose_spec hex) h rfl)

def actualBorelEdgeFlip (D : Set (X × X)) (x : X) : X :=
  if x ∈ Prod.fst '' D then partialEdgeForward D x
  else if x ∈ Prod.snd '' D then partialEdgeBackward D x else x

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem actualBorelEdgeFlip_forward {D : Set (X × X)} (hi : InjOn Prod.fst D) {x y : X}
    (h : (x,y) ∈ D) : actualBorelEdgeFlip D x = y := by
  rw [actualBorelEdgeFlip,ite_eq_left (edge_fst_member.mpr ⟨y,h⟩),partialEdgeForward_reads hi h]

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem actualBorelEdgeFlip_backward {D : Set (X × X)} (hi : InjOn Prod.snd D)
    (hd : Disjoint (Prod.fst '' D) (Prod.snd '' D)) {x y : X} (h : (x,y) ∈ D) :
    actualBorelEdgeFlip D y = x := by
  have hy := edge_snd_member.mpr ⟨x,h⟩
  have hy' : y ∉ Prod.fst '' D := fun h => Set.disjoint_left.mp hd h hy
  rw [actualBorelEdgeFlip,ite_eq_right hy',ite_eq_left hy,partialEdgeBackward_reads hi h]

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem actualBorelEdgeFlip_involutive {D : Set (X × X)}
    (hfst : InjOn Prod.fst D) (hsnd : InjOn Prod.snd D)
    (hd : Disjoint (Prod.fst '' D) (Prod.snd '' D)) :
    Involutive (actualBorelEdgeFlip D) := by
  intro x
  by_cases hf : x ∈ Prod.fst '' D
  · obtain ⟨y,hy⟩ := edge_fst_member.mp hf
    rw [actualBorelEdgeFlip_forward hfst hy,actualBorelEdgeFlip_backward hsnd hd hy]
  · by_cases hs : x ∈ Prod.snd '' D
    · obtain ⟨y,hy⟩ := edge_snd_member.mp hs
      rw [actualBorelEdgeFlip_backward hsnd hd hy,actualBorelEdgeFlip_forward hfst hy]
    · have hx : actualBorelEdgeFlip D x = x := by simp [actualBorelEdgeFlip,hf,hs]
      rw [hx,hx]

theorem partialEdgeForward_measurable {D : Set (X × X)} (mD : MeasurableSet D)
    (hi : InjOn Prod.fst D) : Measurable (partialEdgeForward D) := by
  intro U hU
  have hImg : MeasurableSet (Prod.fst '' D) := mD.image_of_measurable_injOn measurable_fst hi
  have he : partialEdgeForward D ⁻¹' U =
      (Prod.fst '' (D ∩ Prod.snd ⁻¹' U)) ∪ ((Prod.fst '' D)ᶜ ∩ U) := by
    ext x
    by_cases hx : x ∈ Prod.fst '' D
    · obtain ⟨y,hy⟩ := edge_fst_member.mp hx
      have hx' : partialEdgeForward D x = y := partialEdgeForward_reads hi hy
      rw [mem_preimage,hx']
      constructor
      · intro hU'
        exact Or.inl ⟨(x,y),⟨hy,hU'⟩,rfl⟩
      · rintro (⟨⟨a,b⟩,⟨hD,hB⟩,rfl⟩|⟨hn,_⟩)
        · have hEq : b = y := congrArg Prod.snd (hi hD hy rfl)
          change b ∈ U at hB
          rwa [← hEq]
        · exact (hn hx).elim
    · have hN : ¬ ∃ y, (x,y) ∈ D := fun h => hx (edge_fst_member.mpr h)
      have hx' : partialEdgeForward D x = x := by simp [partialEdgeForward,hN]
      rw [mem_preimage,hx']
      constructor
      · intro hxU
        exact Or.inr ⟨hx,hxU⟩
      · rintro (⟨⟨a,b⟩,⟨hD,_⟩,rfl⟩|⟨_,hU'⟩)
        · exact (hN ⟨b,hD⟩).elim
        · exact hU'
  rw [he]
  exact ((mD.inter (measurable_snd hU)).image_of_measurable_injOn measurable_fst
    (hi.mono (Set.inter_subset_left))).union (hImg.compl.inter hU)

theorem partialEdgeBackward_measurable {D : Set (X × X)} (mD : MeasurableSet D)
    (hi : InjOn Prod.snd D) : Measurable (partialEdgeBackward D) := by
  let D' := Prod.swap ⁻¹' D
  have hI : InjOn Prod.fst D' := by
    intro p hp q hq h
    apply Prod.swap_injective
    exact hi (show Prod.swap p ∈ D from hp) (show Prod.swap q ∈ D from hq) h
  have h : partialEdgeBackward D = partialEdgeForward D' := by
    funext y
    rfl
  rw [h]
  exact partialEdgeForward_measurable (measurable_swap mD) hI

theorem actualBorelEdgeFlip_measurable {D : Set (X × X)} (mD : MeasurableSet D)
    (hfst : InjOn Prod.fst D) (hsnd : InjOn Prod.snd D) : Measurable (actualBorelEdgeFlip D) :=
  Measurable.ite (mD.image_of_measurable_injOn measurable_fst hfst)
    (partialEdgeForward_measurable mD hfst)
    (Measurable.ite (mD.image_of_measurable_injOn measurable_snd hsnd)
      (partialEdgeBackward_measurable mD hsnd) measurable_id)

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem actualBorelEdgeFlip_preserves {D : Set (X × X)} {E : X → X → Prop}
    (hf : InjOn Prod.fst D) (hb : InjOn Prod.snd D)
    (hd : Disjoint (Prod.fst '' D) (Prod.snd '' D))
    (hE : Equivalence E) (hD : ∀ p ∈ D, E p.1 p.2) (x : X) : E x (actualBorelEdgeFlip D x) := by
  by_cases h : x ∈ Prod.fst '' D
  · obtain ⟨y,hy⟩ := edge_fst_member.mp h
    exact (actualBorelEdgeFlip_forward hf hy).symm ▸ hD (x,y) hy
  · by_cases h' : x ∈ Prod.snd '' D
    · obtain ⟨y,hy⟩ := edge_snd_member.mp h'
      exact (actualBorelEdgeFlip_backward hb hd hy).symm ▸ hE.symm (hD (y,x) hy)
    · simpa only [actualBorelEdgeFlip,h,h',↓reduceIte] using hE.refl x

end BorelEdgeFlip

end InvariantsUniversality.SmoothFiber9416.SharpUpper

#print axioms InvariantsUniversality.SmoothFiber9416.SharpUpper.actualBorelEdgeFlip_measurable
#print axioms InvariantsUniversality.SmoothFiber9416.SharpUpper.actualBorelEdgeFlip_involutive

open Set Function MeasureTheory
open scoped Classical

namespace InvariantsUniversality.SmoothFiber9416.SharpUpper

section NarrowLNReplay

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem actualInvolutionWalk_preserves (s : ℕ → X → X) {E : X → X → Prop}
    (he : Equivalence E) (h : ∀ x n, E x (s n x)) (w : List ℕ) (x : X) :
    E x (actualInvolutionWalk s w x) := by
  induction w generalizing x with
  | nil => exact he.refl x
  | cons n w ih => exact he.trans (h x n) (ih (s n x))

abbrev EdgeFlipIndex := ℕ × ℕ × ℕ

def edgeFlipIndexOfNat (n : ℕ) : EdgeFlipIndex :=
  (n.unpair.1,n.unpair.2.unpair.1,n.unpair.2.unpair.2)

def edgeFlipIndexToNat (i : EdgeFlipIndex) : ℕ :=
  Nat.pair i.1 (Nat.pair i.2.1 i.2.2)

theorem edgeFlipIndex_roundtrip (i : EdgeFlipIndex) :
    edgeFlipIndexOfNat (edgeFlipIndexToNat i) = i := by
  obtain ⟨a,b,c⟩ := i
  simp only [edgeFlipIndexOfNat,edgeFlipIndexToNat,Nat.unpair_pair]

def flipOrientedGraph (G : ℕ → Set (X × X)) (code : X → ℕ → Bool) (i : EdgeFlipIndex) : Set (X × X) :=
  (G i.1 ∩ Prod.swap ⁻¹' G i.2.1) ∩
    {p | code p.1 i.2.2 = false ∧ code p.2 i.2.2 = true}

omit [StandardBorelSpace X] in
theorem flipOrientedGraph_measurable (G : ℕ → Set (X × X)) (hG : ∀ n, MeasurableSet (G n))
    (code : X → ℕ → Bool) (hc : Measurable code) (i : EdgeFlipIndex) :
    MeasurableSet (flipOrientedGraph G code i) := by
  have hC : Measurable (fun x => code x i.2.2) := (measurable_pi_apply i.2.2).comp hc
  have hf : MeasurableSet {p : X × X | code p.1 i.2.2 = false} :=
    (measurableSet_singleton false).preimage (hC.comp measurable_fst)
  have ht : MeasurableSet {p : X × X | code p.2 i.2.2 = true} :=
    (measurableSet_singleton true).preimage (hC.comp measurable_snd)
  exact ((hG i.1).inter ((hG i.2.1).preimage measurable_swap)).inter (hf.inter ht)

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem flipOrientedGraph_fst_inj (G : ℕ → Set (X × X)) (hG : ∀ n, InjOn Prod.fst (G n))
    (code : X → ℕ → Bool) (i : EdgeFlipIndex) : InjOn Prod.fst (flipOrientedGraph G code i) :=
  (hG i.1).mono (fun _ h => h.1.1)

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem flipOrientedGraph_snd_inj (G : ℕ → Set (X × X)) (hG : ∀ n, InjOn Prod.fst (G n))
    (code : X → ℕ → Bool) (i : EdgeFlipIndex) : InjOn Prod.snd (flipOrientedGraph G code i) := by
  intro p hp q hq he
  apply Prod.swap_injective
  exact hG i.2.1 hp.1.2 hq.1.2 he

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem flipOrientedGraph_disjoint (G : ℕ → Set (X × X)) (code : X → ℕ → Bool)
    (i : EdgeFlipIndex) :
    Disjoint (Prod.fst '' flipOrientedGraph G code i) (Prod.snd '' flipOrientedGraph G code i) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨⟨a,b⟩,hab,rfl⟩ ⟨⟨u,v⟩,huv,hv⟩
  have ha : code a i.2.2 = false := hab.2.1
  have hV : code v i.2.2 = true := huv.2.2
  have hEq : v = a := hv
  rw [hEq,ha] at hV
  contradiction

theorem present_actualCBER_by_Borel_involutions
    (E : X → X → Prop) (he : Equivalence E)
    (hB : MeasurableSet {p : X×X | E p.1 p.2}) (hC : ∀ y, {x | E x y}.Countable)
    (code : X → ℕ → Bool) (hc : Measurable code) (hi : Injective code) :
    ∃ s : ℕ → X → X, (∀ n, Involutive (s n)) ∧ (∀ n, Measurable (s n)) ∧
      (∀ x n, E x (s n x)) ∧ (∀ x y, E x y → ∃ w, actualInvolutionWalk s w x = y) := by
  have hVert (x : X) : {y : X | (x,y) ∈ {p : X×X | E p.1 p.2}}.Countable :=
    (hC x).mono (fun _ h => he.symm h)
  obtain ⟨G,hGM,hGI,_,hUnion⟩ :=
    LusinNovikov.exists_disjoint_injOn_fst_iUnion_eq_of_countable_sections hB hVert
  let D (j : EdgeFlipIndex) := flipOrientedGraph G code j
  let s (n : ℕ) := actualBorelEdgeFlip (D (edgeFlipIndexOfNat n))
  have hM (j : EdgeFlipIndex) : MeasurableSet (D j) := flipOrientedGraph_measurable G hGM code hc j
  have hf (j : EdgeFlipIndex) : InjOn Prod.fst (D j) := flipOrientedGraph_fst_inj G hGI code j
  have hb (j : EdgeFlipIndex) : InjOn Prod.snd (D j) := flipOrientedGraph_snd_inj G hGI code j
  have hd (j : EdgeFlipIndex) : Disjoint (Prod.fst '' D j) (Prod.snd '' D j) :=
    flipOrientedGraph_disjoint G code j
  have hp (j : EdgeFlipIndex) (q : X×X) (h : q ∈ D j) : E q.1 q.2 := by
    have hu : q ∈ ⋃ n, G n := mem_iUnion.mpr ⟨j.1,h.1.1⟩
    rw [hUnion] at hu
    exact hu
  have hName (j : EdgeFlipIndex) : s (edgeFlipIndexToNat j) = actualBorelEdgeFlip (D j) := by
    change actualBorelEdgeFlip (D (edgeFlipIndexOfNat (edgeFlipIndexToNat j))) = _
    rw [edgeFlipIndex_roundtrip]
  refine ⟨s,fun n => actualBorelEdgeFlip_involutive (hf _) (hb _) (hd _),
    fun n => actualBorelEdgeFlip_measurable (hM _) (hf _) (hb _),
    fun x n => actualBorelEdgeFlip_preserves (hf _) (hb _) (hd _) he (hp _) x,?_⟩
  intro x y hxy
  by_cases heq : x=y
  · exact ⟨[],heq⟩
  · have hDiff : ∃ n, code x n ≠ code y n := by
      by_contra h
      apply heq
      apply hi
      funext n
      exact not_not.mp (fun h' => h ⟨n,h'⟩)
    obtain ⟨n,hn⟩ := hDiff
    have h₁ : (x,y) ∈ ⋃ j, G j := by rw [hUnion]; exact hxy
    have h₂ : (y,x) ∈ ⋃ j, G j := by rw [hUnion]; exact he.symm hxy
    obtain ⟨i,hi⟩ := mem_iUnion.mp h₁
    obtain ⟨j,hj⟩ := mem_iUnion.mp h₂
    cases hx : code x n <;> cases hy : code y n
    · exact (hn (hx.trans hy.symm)).elim
    · let k : EdgeFlipIndex := (i,j,n)
      have hMem : (x,y) ∈ D k := ⟨⟨hi,hj⟩,hx,hy⟩
      refine ⟨[edgeFlipIndexToNat k],?_⟩
      change s (edgeFlipIndexToNat k) x = y
      rw [hName]
      exact actualBorelEdgeFlip_forward (hf k) hMem
    · let k : EdgeFlipIndex := (j,i,n)
      have hMem : (y,x) ∈ D k := ⟨⟨hj,hi⟩,hy,hx⟩
      refine ⟨[edgeFlipIndexToNat k],?_⟩
      change s (edgeFlipIndexToNat k) x = y
      rw [hName]
      exact actualBorelEdgeFlip_backward (hb k) (hd k) hMem
    · exact (hn (hx.trans hy.symm)).elim


end NarrowLNReplay


section OppositeEndpoint

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

theorem actualCBER_to_binary_F2_from_literal_LN
    (E : X → X → Prop) (he : Equivalence E)
    (hB : MeasurableSet {p : X×X | E p.1 p.2}) (hC : ∀ y, {x | E x y}.Countable)
    (code : X → ℕ → Bool) (hc : Measurable code) (hi : Injective code) :
    ∃ g : X → FreeTwoNames, Measurable g ∧ ∀ x y, E x y ↔ freeTwoShiftOrbit (g x) (g y) := by
  obtain ⟨s,hs,hM,hE,hReach⟩ := present_actualCBER_by_Borel_involutions E he hB hC code hc hi
  exact actualCBER_to_binary_F2_of_its_involutions s hs hM code hc hi E he hE hReach


end OppositeEndpoint

end InvariantsUniversality.SmoothFiber9416.SharpUpper

#print axioms InvariantsUniversality.SmoothFiber9416.SharpUpper.present_actualCBER_by_Borel_involutions
#print axioms InvariantsUniversality.SmoothFiber9416.SharpUpper.actualCBER_to_binary_F2_from_literal_LN
