import IU822Base

/-!
Membership-language predicates for the two large-domain clauses of Lemma 8.2.2.
All indices, graphs, cuts and families live in the given structure. A measure is
an internal function on the least cylinder-generated σ-algebra. Its values are
strict lower rational cuts in [0,1], including the empty cut for 0.
-/

namespace IU822Internal

universe u

variable {M : Type u} [L.Structure M]

namespace DiagProb

def cantorSubset (A : M) : Prop :=
  ∀ r : M, mem r A → binary r

def agrees (r x n : M) : Prop :=
  ∀ i : M, mem i n → ∀ b : M, app r i b ↔ app x i b

def cylinder (A r n : M) : Prop :=
  ∀ x : M, mem x A ↔ binary x ∧ agrees x r n

def sequenceIn (F D : M) : Prop :=
  ∃ w : M, omega w ∧ graph F w D

def inUnion (F r : M) : Prop :=
  ∃ i A : M, nat i ∧ app F i A ∧ mem r A

def unionOf (F A : M) : Prop :=
  ∀ r : M, mem r A ↔ inUnion F r

def cylinderSigma (D : M) : Prop :=
  (∀ A : M, mem A D → cantorSubset A) ∧
  (∀ r n : M, binary r → nat n → ∃ A : M, mem A D ∧ cylinder A r n) ∧
  (∀ A : M, mem A D → ∃ B : M, mem B D ∧
    ∀ r : M, mem r B ↔ binary r ∧ ¬ mem r A) ∧
  (∀ F : M, sequenceIn F D → ∃ A : M, mem A D ∧ unionOf F A)

def borel (A : M) : Prop :=
  cantorSubset A ∧ ∀ D : M, cylinderSigma D → mem A D

def borelFamily (D : M) : Prop :=
  cylinderSigma D ∧ ∀ A : M, mem A D ↔ borel A

def disjointSequence (F : M) : Prop :=
  ∀ i j : M, nat i → nat j → i ≠ j →
    ∀ A B : M, app F i A → app F j B → ∀ r : M, mem r A → ¬ mem r B

def nowhereDense (A : M) : Prop :=
  cantorSubset A ∧ ∀ r n : M, binary r → nat n →
    ∃ x m : M, binary x ∧ nat m ∧ (m = n ∨ mem n m) ∧
      agrees x r n ∧ ∀ y : M, mem y A → ¬ agrees y x m

/- A pair (a,b) denotes a/b. Membership of the pair in a cut expresses a
strict inequality. Roundedness gives both downward closure and invariance
under changing the representative of a rational. -/
def fraction (a b : M) : Prop :=
  nat a ∧ nat b ∧ ¬ zero b

def ratioLT (a b c d : M) : Prop :=
  ∃ x y : M, mul a d x ∧ mul c b y ∧ mem x y

def unitCut (v : M) : Prop :=
  (∀ p : M, mem p v → ∃ a b : M,
    orderedPair p a b ∧ fraction a b ∧ mem a b) ∧
  (∀ a b : M, fraction a b →
    (app v a b ↔ ∃ c d : M, fraction c d ∧ app v c d ∧ ratioLT a b c d))

def rationalValue (v a b : M) : Prop :=
  unitCut v ∧ fraction a b ∧
    ∀ x y : M, fraction x y → (app v x y ↔ ratioLT x y a b)

/- The common denominator e can be arbitrarily large. Allow the lower
approximation 0 even for the empty cut, so adding zero has its actual meaning. -/
def sumCut (v w z : M) : Prop :=
  ∀ x y : M, fraction x y →
    (app z x y ↔ ∃ a b e s : M, fraction a e ∧ fraction b e ∧
      (zero a ∨ app v a e) ∧ (zero b ∨ app w b e) ∧ add a b s ∧ ratioLT x y s e)

def partialSums (μ F S : M) : Prop :=
  (∃ D : M, sequenceIn S D) ∧
  (∀ i p : M, nat i → app S i p → unitCut p) ∧
  (∃ o : M, zero o ∧ app S o o) ∧
  ∀ i j : M, nat i → succ i j →
    ∃ A v p q : M, app F i A ∧ app μ A v ∧ app S i p ∧ app S j q ∧ sumCut p v q

def countablyAdditive (μ D : M) : Prop :=
  ∀ F : M, sequenceIn F D → disjointSequence F →
    ∃ A v S : M, unionOf F A ∧ app μ A v ∧ partialSums μ F S ∧
      ∀ x y : M, fraction x y →
        (app v x y ↔ ∃ i p : M, nat i ∧ app S i p ∧ app p x y)

def normalized (μ : M) : Prop :=
  ∃ C v o one : M, (∀ r : M, mem r C ↔ binary r) ∧
    app μ C v ∧ zero o ∧ succ o one ∧ rationalValue v one one ∧ app μ o o

def twoPower (n k : M) : Prop :=
  nat n ∧ nat k ∧ ∃ m F D o one : M, succ n m ∧ graph F m D ∧
    zero o ∧ succ o one ∧ app F o one ∧ app F n k ∧
      ∀ i : M, mem i n → ∃ j x y : M, succ i j ∧ app F i x ∧ app F j y ∧ add x x y

end DiagProb

open DiagProb

def borelProbability (μ : M) : Prop :=
  ∃ D C : M, borelFamily D ∧ graph μ D C ∧
    (∀ A v : M, mem A D → app μ A v → unitCut v) ∧
    normalized μ ∧ countablyAdditive μ D

def fairCoin (μ : M) : Prop :=
  borelProbability μ ∧
    ∀ r n : M, binary r → nat n →
      ∃ A v o one k : M, cylinder A r n ∧ app μ A v ∧ zero o ∧ succ o one ∧
        twoPower n k ∧ rationalValue v one k

def conull (μ E : M) : Prop :=
  cantorSubset E ∧ ∃ B o : M, borel B ∧ zero o ∧ app μ B o ∧
    ∀ r : M, binary r → ¬ mem r E → mem r B

def comeager (E : M) : Prop :=
  cantorSubset E ∧ ∃ F D : M, sequenceIn F D ∧
    (∀ i A : M, nat i → app F i A → nowhereDense A) ∧
    ∀ r : M, binary r → ¬ mem r E → inUnion F r

theorem conull_binary {μ E r : M} (h : conull μ E) (hr : mem r E) : binary r :=
  h.1 r hr

theorem comeager_binary {E r : M} (h : comeager E) (hr : mem r E) : binary r :=
  h.1 r hr

theorem fairCoin_borelProbability {μ : M} (h : fairCoin μ) : borelProbability μ :=
  h.1

/- The two projections of a Kuratowski code are unambiguous even if the
two coordinates coincide. This argument only uses the defining memberships. -/
private theorem first_mem_of_pair {p x y s : M} (h : orderedPair p x y)
    (hs : mem s p) : mem x s := by
  obtain ⟨a, b, ha, hb, hp⟩ := h
  rcases (hp s).mp hs with rfl | rfl
  · exact (ha x).mpr (Or.inl rfl)
  · exact (hb x).mpr (Or.inl rfl)

private theorem coords_of_pair {p x y : M} (h : orderedPair p x y) (z : M) :
    (∃ s, mem s p ∧ mem z s) ↔ z = x ∨ z = y := by
  obtain ⟨a, b, ha, hb, hp⟩ := h
  constructor
  · rintro ⟨s, hs, hz⟩
    rcases (hp s).mp hs with rfl | rfl
    · exact Or.inl (((ha z).mp hz).elim id id)
    · exact (hb z).mp hz
  · exact fun hz => ⟨b, (hp b).mpr (Or.inr rfl), (hb z).mpr hz⟩

theorem orderedPair_inj {p x y u v : M} (h : orderedPair p x y)
    (k : orderedPair p u v) : x = u ∧ y = v := by
  have hxu : x = u := by
    obtain ⟨s, t, hs, _, hp⟩ := k
    exact ((hs x).mp (first_mem_of_pair h ((hp s).mpr (Or.inl rfl)))).elim id id
  refine ⟨hxu, ?_⟩
  have hcoord (z : M) := (coords_of_pair h z).symm.trans (coords_of_pair k z)
  rcases (hcoord y).mp (Or.inr rfl) with hy | hy
  · rcases (hcoord v).mpr (Or.inr rfl) with hv | hv
    · exact hy.trans (hxu.symm.trans hv.symm)
    · exact hv.symm
  · exact hy

theorem app_typed {f A B x y : M} (hg : graph f A B) (hx : app f x y) :
    mem x A ∧ mem y B := by
  obtain ⟨p, hp, hm⟩ := hx
  obtain ⟨a, b, ha, hb, hk⟩ := hg.1 p hm
  obtain ⟨rfl, rfl⟩ := orderedPair_inj hp hk
  exact ⟨ha, hb⟩

theorem app_unique {f A B x y z : M} (hg : graph f A B)
    (hy : app f x y) (hz : app f x z) : y = z := by
  obtain ⟨_, _, hu⟩ := hg.2 x (app_typed hg hy).1
  exact (hu y hy).trans (hu z hz).symm

namespace DiagProb

theorem agrees_refl (x n : M) : agrees x x n :=
  fun _ _ _ => Iff.rfl

theorem agrees_symm {x y n : M} (h : agrees x y n) : agrees y x n :=
  fun i hi b => (h i hi b).symm

theorem agrees_trans {x y z n : M} (h : agrees x y n) (k : agrees y z n) : agrees x z n :=
  fun i hi b => (h i hi b).trans (k i hi b)

theorem agrees_shorten {x y m n : M} (h : agrees x y n) (hs : sub m n) : agrees x y m :=
  fun i hi b => h i (hs i hi) b

def openCantor (A : M) : Prop :=
  cantorSubset A ∧ ∀ r : M, mem r A → ∃ n : M, nat n ∧
    ∀ x : M, binary x → agrees x r n → mem x A

def closedCantor (A : M) : Prop :=
  cantorSubset A ∧ ∀ r : M, binary r → ¬ mem r A → ∃ n : M, nat n ∧
    ∀ x : M, binary x → agrees x r n → ¬ mem x A

/- Density of an open set in the cylinder basis, with the refinement
explicit so that the next finite play can be read from its witness. -/
def denseOpen (U : M) : Prop :=
  openCantor U ∧ ∀ r n : M, binary r → nat n →
    ∃ x m : M, binary x ∧ nat m ∧ (m = n ∨ mem n m) ∧ agrees x r n ∧
      ∀ y : M, binary y → agrees y x m → mem y U

theorem nowhereDense_complement {A U : M} (hu : denseOpen U)
    (ha : ∀ r, mem r A ↔ binary r ∧ ¬ mem r U) : nowhereDense A := by
  refine ⟨fun r hr => ((ha r).mp hr).1, fun r n hr hn => ?_⟩
  obtain ⟨x, m, hx, hm, hmn, hxr, hfull⟩ := hu.2 r n hr hn
  refine ⟨x, m, hx, hm, hmn, hxr, fun y hy hyx => ?_⟩
  obtain ⟨hb, hnot⟩ := (ha y).mp hy
  exact hnot (hfull y hb hyx)

theorem cylinder_clopen {A x n : M} (h : cylinder A x n) (hn : nat n) :
    openCantor A ∧ closedCantor A := by
  have hsub : cantorSubset A := fun r hr => ((h r).mp hr).1
  constructor
  · refine ⟨hsub, fun r hr => ⟨n, hn, fun y hy ha => ?_⟩⟩
    exact (h y).mpr ⟨hy, agrees_trans ha ((h r).mp hr).2⟩
  · refine ⟨hsub, fun r hr hnot => ⟨n, hn, fun y _ ha hym => hnot ?_⟩⟩
    exact (h r).mpr ⟨hr, agrees_trans (agrees_symm ha) ((h y).mp hym).2⟩

theorem cylinder_refinement {A B x y m n : M} (ha : cylinder A x m)
    (hb : cylinder B y n) (hxy : mem y A) (hsub : sub m n) : sub B A :=
  fun r hr => (ha r).mpr ⟨((hb r).mp hr).1,
    agrees_trans (agrees_shorten ((hb r).mp hr).2 hsub) ((ha y).mp hxy).2⟩

theorem borel_sequence {F C D : M} (hD : borelFamily D) (hF : sequenceIn F C)
    (hb : ∀ i A : M, nat i → app F i A → borel A) : sequenceIn F D := by
  obtain ⟨w, hw, hg⟩ := hF
  refine ⟨w, hw, ?_, hg.2⟩
  intro p hp
  obtain ⟨i, A, hi, _, ha⟩ := hg.1 p hp
  exact ⟨i, A, hi, (hD.2 A).mpr (hb i A ⟨w, hw, hi⟩ ⟨p, ha, hp⟩), ha⟩

end DiagProb

theorem comeager_of_dense_open {E F D : M} (he : cantorSubset E)
    (hf : sequenceIn F D)
    (hd : ∀ i A, nat i → app F i A →
      ∃ U, denseOpen U ∧ ∀ r, mem r A ↔ binary r ∧ ¬ mem r U)
    (hgood : ∀ r, binary r → (∀ i A, nat i → app F i A → ¬ mem r A) → mem r E) :
    comeager E := by
  refine ⟨he, F, D, hf, ?_, ?_⟩
  · intro i A hi ha
    obtain ⟨U, hu, hc⟩ := hd i A hi ha
    exact nowhereDense_complement hu hc
  · intro r hr hn
    apply Classical.byContradiction
    exact fun h => hn (hgood r hr (fun i A hi ha hm => h ⟨i, A, hi, ha, hm⟩))

theorem borelProbability.value {μ A : M} (h : borelProbability μ) (ha : borel A) :
    ∃ v, app μ A v ∧ unitCut v ∧ ∀ w, app μ A w → w = v := by
  obtain ⟨D, _, hD, hg, hcut, _⟩ := h
  have hm := (hD.2 A).mpr ha
  obtain ⟨v, hv, hu⟩ := hg.2 A hm
  exact ⟨v, hv, hcut A v hm hv, hu⟩

theorem borelProbability.cylinder_value {μ r n : M} (h : borelProbability μ)
    (hr : binary r) (hn : nat n) :
    ∃ A v, cylinder A r n ∧ borel A ∧ openCantor A ∧ closedCantor A ∧
      app μ A v ∧ unitCut v := by
  have hμ := h
  obtain ⟨D, _, hD, _⟩ := hμ
  obtain ⟨A, ha, hc⟩ := hD.1.2.1 r n hr hn
  have hb := (hD.2 A).mp ha
  obtain ⟨v, hv, hu, _⟩ := borelProbability.value h hb
  obtain ⟨ho, hf⟩ := cylinder_clopen hc hn
  exact ⟨A, v, hc, hb, ho, hf, hv, hu⟩

theorem borelProbability.borel_complement {μ A : M} (h : borelProbability μ)
    (ha : borel A) : ∃ B, borel B ∧ ∀ r, mem r B ↔ binary r ∧ ¬ mem r A := by
  obtain ⟨D, _, hD, _⟩ := h
  obtain ⟨B, hb, hc⟩ := hD.1.2.2.1 A ((hD.2 A).mpr ha)
  exact ⟨B, (hD.2 B).mp hb, hc⟩

theorem borelProbability.borel_union {μ F C : M} (h : borelProbability μ)
    (hF : sequenceIn F C) (hb : ∀ i A : M, nat i → app F i A → borel A) :
    ∃ A, borel A ∧ unionOf F A := by
  obtain ⟨D, _, hD, _⟩ := h
  obtain ⟨A, ha, hu⟩ := hD.1.2.2.2 F (borel_sequence hD hF hb)
  exact ⟨A, (hD.2 A).mp ha, hu⟩

theorem borelProbability.series {μ F C : M} (h : borelProbability μ)
    (hF : sequenceIn F C) (hb : ∀ i A : M, nat i → app F i A → borel A)
    (hd : disjointSequence F) :
    ∃ A v S : M, borel A ∧ unionOf F A ∧ app μ A v ∧ unitCut v ∧ partialSums μ F S ∧
      ∀ x y : M, fraction x y →
        (app v x y ↔ ∃ i p : M, nat i ∧ app S i p ∧ app p x y) := by
  obtain ⟨D, _, hD, hg, hcut, _, hsum⟩ := h
  obtain ⟨A, v, S, hu, hv, hs, hsup⟩ := hsum F (borel_sequence hD hF hb) hd
  have ha := (app_typed hg hv).1
  exact ⟨A, v, S, (hD.2 A).mp ha, hu, hv, hcut A v ha hv, hs, hsup⟩

/- The positive remainder used when extracting the oracle pieces has a
strict rational lower bound above another nonnegative rational. -/
theorem borelProbability.positive_remainder {μ E : M} (h : borelProbability μ)
    (he : borel E) (hne : ¬ conull μ E) :
    ∃ B v : M, borel B ∧ (∀ r, mem r B ↔ binary r ∧ ¬ mem r E) ∧ app μ B v ∧
      ∃ a b c d : M, fraction a b ∧ fraction c d ∧ ratioLT a b c d ∧ app v c d := by
  obtain ⟨B, hb, hcomp⟩ := h.borel_complement he
  obtain ⟨v, hv, hcut, _⟩ := h.value hb
  have hp : ∃ p : M, mem p v := by
    apply Classical.byContradiction
    intro hempty
    exact hne ⟨he.1, B, v, hb, fun p hm => hempty ⟨p, hm⟩, hv,
      fun r hr hrE => (hcomp r).mpr ⟨hr, hrE⟩⟩
  obtain ⟨p, hm⟩ := hp
  obtain ⟨a, b, hab, hf, _⟩ := hcut.1 p hm
  obtain ⟨c, d, hcd, hc, hlt⟩ := (hcut.2 a b hf).mp ⟨p, hab, hm⟩
  exact ⟨B, v, hb, hcomp, hv, a, b, c, d, hf, hcd, hlt, hc⟩

end IU822Internal
