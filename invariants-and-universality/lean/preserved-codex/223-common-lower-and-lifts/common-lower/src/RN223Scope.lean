import RN223Extension

/-! Conditional arbitrary-membership-model scope of §2.2.3.
The input a is arbitrary. In particular every coded Rows M I a is allowed.
No claim of a completed fair law or countable alternative-lift uniqueness. -/
open IU16410 IU823FO.Machine IU222FO
open IU823FO hiding row
noncomputable section
namespace IU223FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U : M.obj}
variable {S₀ p e R : M.obj}

/-- Match arbitrary alternative laws on finitely many coordinates,
with arbitrary pointwise representatives on all other coordinates. -/
theorem cofinite_lifts (ad : AD M) (sec : Sections M) (f : Family M I J H)
    (hp : Emb M I p) (he : Emb M J e) (u : Head M J U)
    (l : Lift M I J a H I R) (pres : ∀ j, M.mem j J → ¬ M.mem j U →
      Typical M I (fun t => Raw M (read M R j) t = Output M I a (read M H j) t)) (B : M.obj) :
    Typical M M.omega (fun t => M.mem (product M I J a H p e t) B) ↔
    Typical M M.omega (fun t => M.mem (rawVector M J I R p e t) B) := by
  apply (finite_switch sec f l hp hp he u B).trans
  let P := fun j t => entry M I a H I R p p e U t j =
    Raw M (read M R j) (copy M I p (slot M e j) t)
  have dp : D (base M).up (fun z => P z.1 z.2) := by unfold P entry Raw Output slot; cp223
  apply eq_rates
  apply (simultaneous_of_ad ad (countable_omega M) (J:=J) ⟨e,he⟩ P dp ?_).imp
  · intro t _ h
    exact iff_of_eq (congrArg (fun x => M.mem x B)
      (array_eq (array_spec (entry_code _ _ _ _ _ _ _ _ _ _ _)) (rawSpec _ _ _ _ _ _ _) h))
  intro j hj
  by_cases w : M.mem j U
  · exact typical_all (fun _ _ => ite_eq_left w)
  apply (pull (into_copy hp (slot M e j)) (pres _ hj w)).imp
  intro t _ h
  exact (ite_eq_right w).trans h.symm

def EssentialAt (M : Model.{u}) (I J a H S₀ : M.obj) :=
  ∀ j, M.mem j J → ∀ i, M.mem i I →
    (M.mem i (read M S₀ j) ↔ Positive M (extended M I) (changed M I a (read M H j) i))

theorem support_essential (m : FairFacts M) (sl : FiniteSlices M) (capI : CaptureFor M I)
    (c : CountableIn M I) (f : Family M I J H) (s : Supports M I J a H S₀) :
    EssentialAt M I J a H S₀ := by
  intro j hj
  obtain ⟨F,_,t,w⟩ := essential_of_inputs m sl capI c (f _ hj) a
  obtain ⟨_,_,v,k⟩ := witness c (typical_pair (read_exact (s.2 _ hj)) t)
  rw [exact_unique v k]
  exact w

def Pattern (M : Model.{u}) (I J a H S₀ : M.obj) :=
  Typical M I (fun r => ∀ U, Head M J U → (∃ j, M.mem j U) →
    (Overlap M S₀ U ↔ Common M I a H U r))

def Intrinsic (M : Model.{u}) (I J a H S₀ : M.obj) :=
  ∀ I' b H' T, CountableIn M I' → Family M I' J H' → Supports M I' J b H' T →
    law M I J a H = law M I' J b H' → ∀ U, M.sub U J → (∃ j, M.mem j U) →
      (Overlap M S₀ U ↔ Overlap M T U)

def Pairs (M : Model.{u}) (I J a H S₀ : M.obj) :=
  ∀ j k, M.mem j J → M.mem k J →
    (PairLaw M I a (read M H j) (read M H k) ↔ Disjoint M (read M S₀ j) (read M S₀ k)) ∧
    ∀ L R K T q e, Matches M I a (read M H j) L R → Matches M I a (read M H k) K T →
      Emb M L q → Emb M K e →
        (PairWith M I a (read M H j) (read M H k) L R K T q e ↔
          Disjoint M (read M S₀ j) (read M S₀ k))

def JointWith (M : Model.{u}) (I J a H L R q e : M.obj) :=
  ∀ b, Typical M I (fun r => M.mem (vector M I J a H r) b) ↔
    Typical M M.omega (fun t => M.mem (rawVector M J L R q e t) b)

def Samples (M : Model.{u}) (I J a H : M.obj) :=
  JointLaw M I J a H ∧
  (∀ R p e, Presents M I J a H R → Emb M I p → Emb M J e → JointWith M I J a H I R p e) ∧
  (FiniteIn M J → ∀ L R q e, Lift M I J a H L R → Emb M L q → Emb M J e →
    JointWith M I J a H L R q e) ∧
  ∀ U R p e, Head M J U → Lift M I J a H I R → Emb M I p → Emb M J e →
    (∀ j, M.mem j J → ¬ M.mem j U →
      Typical M I (fun t => Raw M (read M R j) t = Output M I a (read M H j) t)) →
    JointWith M I J a H I R p e

theorem samples_of_joint (ad : AD M) (sec : Sections M) (c : CountableIn M I)
    (f : Family M I J H) (u : JointLaw M I J a H) : Samples M I J a H := by
  refine ⟨u,?_,?_,?_⟩
  · exact fun _ _ _ r hp he b => (u _ _ hp he b).trans (all_presentations ad hp he r b)
  · obtain ⟨p,hp⟩ := c
    exact fun fin _ _ _ _ l hq he b =>
      (u p _ hp he b).trans (finite_lifts sec f l hp hq he fin b)
  · exact fun _ _ _ _ h l hp he r b =>
      (u _ _ hp he b).trans (cofinite_lifts ad sec f hp he h l r b)

/-- The full common-lower and independence implications on existing
singleton readers. These use only section Fubini beyond internal AD. -/
theorem common_lower_of_readers (ad : AD M) (sec : Sections M)
    (c : CountableIn M I) (q : CountableIn M J)
    (f : Family M I J H) (s : Supports M I J a H S₀) :
    Pattern M I J a H S₀ ∧ Intrinsic M I J a H S₀ ∧ Pairs M I J a H S₀ ∧
    (Pairwise M I J a H ↔ Apart M J S₀) ∧
    (Pairwise M I J a H → Samples M I J a H) := by
  refine ⟨common_lower_criterion ad sec c q f s,?_,?_,pairwise_iff ad sec c f s,
    fun h => samples_of_joint ad sec c f (pairwise_joint ad sec c f s h)⟩
  · exact fun _ _ _ _ v g t eq _ => same_nerve ad sec c v q f g s t eq
  intro j k hj hk
  exact ⟨pair_iff ad sec c (f _ hj) (f _ hk) (s.2 _ hj) (s.2 _ hk),
    fun _ _ _ _ _ _ => pair_with_iff ad sec c (f _ hj) (f _ hk) (s.2 _ hj) (s.2 _ hk)⟩

/-- Bind the public singleton reader to these particular dyadic laws.
There is no capture hypothesis on the finite branch. -/
theorem common_lower_of_inputs (ad : AD M) (sec : Sections M) (zero : ZeroOne M)
    (sl : FiniteSlices M) (c : CountableIn M I) (q : CountableIn M J)
    (capture : ¬ FiniteIn M I → CaptureFor M I) (a : M.obj) (f : Family M I J H) :
    ∃ S₀, Supports M I J a H S₀ ∧ EssentialAt M I J a H S₀ ∧
      Pattern M I J a H S₀ ∧ Intrinsic M I J a H S₀ ∧ Pairs M I J a H S₀ ∧
      (Pairwise M I J a H ↔ Apart M J S₀) ∧
      (Pairwise M I J a H → Samples M I J a H) := by
  have m := fair ad sec zero
  have l : CaptureFor M I := by
    by_cases e : FiniteIn M I
    · exact capture_finite e
    exact capture e
  obtain ⟨S₀,s⟩ := from_222 m sl l c f a
  exact ⟨S₀,s,support_essential m sl l c f s,common_lower_of_readers ad sec c q f s⟩

end IU223FO
