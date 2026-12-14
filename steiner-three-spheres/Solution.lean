module
public import Steiner

@[expose] public section

noncomputable section
namespace Steiner.Spheres
open Raw Elim Polynomial
open Disphenoid (integers)

/-- A test ball is determined by three face contacts and external contact
with the insphere. Both characterizations are biconditionals: they also
assert existence, positivity of the radii and uniqueness. -/
def Tests (v : I → V) (B : I → Ball) : Prop :=
  ∃ c : Ball,
    (∀ b, inside v b ∧ (∀ i, touches v b i) ↔ b = c) ∧
    (∀ i b, inside v b ∧ (∀ j, j ≠ i → touches v b j) ∧ c.contacts b ↔ b = B i)

/-- Count exact external contacts once each. An overlap is not a contact. -/
def h (B : I → Ball) :=
  Nat.card {p : I × I // p.1 < p.2 ∧ (B p.1).contacts (B p.2)}

/-- Positive gap between two closed test balls. -/
def gap (B : I → Ball) (i j : I) :=
  (B i).radius + (B j).radius < ‖(B i).center - (B j).center‖

def disjoint (B : I → Ball) := ∀ ⦃i j : I⦄, i ≠ j → gap B i j

/-- Every triple has at least one radius outside the radical closure
of the rationals, even allowing complex intermediate quantities. -/
def obstruction (v : I → V) :=
  ∀ S : Inclusive v, ∃ b ∈ S.val, (b.radius : ℂ) ∉ solvableByRad ℚ ℂ

/-- A distinct triple is listed in increasing order. For a repeated
corner, list it twice first. Its test ball must overlap the third
corner's test ball strictly, not just touch. -/
abbrev Pattern := I × I × I

def enabled (B : I → Ball) (p : Pattern) :=
  ((p.1 < p.2.1 ∧ p.2.1 < p.2.2) ∧
    gap B p.1 p.2.1 ∧ gap B p.1 p.2.2 ∧ gap B p.2.1 p.2.2) ∨
  ((p.1 = p.2.1 ∧ p.1 ≠ p.2.2) ∧
    ¬ gap B p.1 p.2.2 ∧ ¬ (B p.1).contacts (B p.2.2))

lemma canonicalTests {v : I → V} (hd : orientedVolume v ≠ 0) :
    Tests v (testBall v hd) :=
  ⟨inball v, unique_insphere hd, fun i b => unique_test hd b i⟩

lemma identify {v : I → V} (hd : orientedVolume v ≠ 0) {B : I → Ball} (t : Tests v B) :
    B = testBall v hd := by
  obtain ⟨c, hc, hB⟩ := t
  have he : c = inball v := (unique_insphere hd c).mp ((hc c).mpr rfl)
  subst c
  funext i
  exact (unique_test hd (B i) i).mp ((hB i (B i)).mpr rfl)

/-- The four test balls exist and are unique for any tetrahedron. -/
theorem test_balls (v : I → V) (hd : orientedVolume v ≠ 0) :
    ∃! B : I → Ball, Tests v B := by
  exact ⟨testBall v hd, canonicalTests hd, fun _ => identify hd⟩

/-- No vertex occurs in two touching or overlapping pairs. -/
theorem matching (v : I → V) (hd : orientedVolume v ≠ 0) (B : I → Ball)
    (t : Tests v B) (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ¬ gap B i j → gap B i k := by
  rw [identify hd t]
  exact Raw.matching hd ij ik jk

/-- Every strict triple comes from exactly one enabled corner pattern,
and each such pattern gives exactly one unordered triple. The corner of
each ball is identified by the face it misses. -/
theorem positions (v : I → V) (hd : orientedVolume v ≠ 0) (B : I → Ball)
    (t : Tests v B) :
    ∃ f : {p : Pattern // enabled B p} ≃ Strict v, ∀ p,
      ∃ a b c : Ball,
        ¬ touches v a p.val.1 ∧ ¬ touches v b p.val.2.1 ∧ ¬ touches v c p.val.2.2 ∧
        ∀ d, d ∈ (f p).val ↔ d = a ∨ d = b ∨ d = c := by
  classical
  rw [identify hd t]
  let U := normalized v hd
  have hg : ∀ i j, gap (testBall v hd) i j ↔ 0 < U.δ i j :=
    fun i j => (separated_iff hd i j).trans (U.apart_iff i j)
  have hc : ∀ i j, (testBall v hd i).contacts (testBall v hd j) ↔ U.δ i j = 0 :=
    fun i j => (contacts_rescale hd _ _).trans (U.testBall_contact i j)
  have e : ∀ p : Pattern, enabled (testBall v hd) p ↔ U.enabled p := by
    intro p
    simp only [enabled, Frame.enabled, Sorted, Doubled, Frame.permitted, hg, hc,
      not_lt, ← ne_eq, ← lt_iff_le_and_ne]
  let e₀ : {p : Pattern // enabled (testBall v hd) p} ≃ U.Key :=
    ⟨fun p => ⟨p.1,(e p.1).mp p.2⟩, fun k => ⟨k.1,(e k.1).mpr k.2⟩, fun _ => rfl, fun _ => rfl⟩
  refine ⟨(e₀.trans U.strict_equiv).trans (strictEquiv v hd), ?_⟩
  intro p
  let k := e₀ p
  let z := U.choice k
  have hx := (U.choice_spec k).2
  have miss : ∀ i x, UnitOpen x → ¬ touches v (rescale v (U.corner i x)) i := by
    intro i x h
    have hm := (U.strict_iff i _).mpr ⟨x,h,rfl⟩
    exact fun he => hm.2 ((touches_rescale hd hm.1.1 i).mp he)
  refine ⟨_,_,_,miss p.1.1 _ hx.1,miss p.1.2.1 _ hx.2.1,miss p.1.2.2 _ hx.2.2.1,?_⟩
  intro d
  change d ∈ Finset.map (toPhysical v hd).toEmbedding (U.place p.1 z) ↔ _
  simp only [Frame.place, Finset.map_insert, Finset.map_singleton, Finset.mem_insert,
    Finset.mem_singleton, show ∀ b, (toPhysical v hd).toEmbedding b = rescale v b from fun _ => rfl]
  rfl

/-- A touching pair gives exactly one additional solution. These are
precisely the triples containing the insphere, and the other two balls
are the test balls of that pair. -/
theorem insphere_pairs (v : I → V) (hd : orientedVolume v ≠ 0) (B : I → Ball)
    (t : Tests v B) (c : Ball) (hc : inside v c ∧ ∀ i, touches v c i) :
    ∃ f : {p : I × I // p.1 < p.2 ∧ (B p.1).contacts (B p.2)} ≃
      {S : Inclusive v // c ∈ S.val},
      ∀ p d, d ∈ (f p).val.val ↔ d = c ∨ d = B p.val.1 ∨ d = B p.val.2 := by
  classical
  rw [identify hd t, (unique_insphere hd c).mp hc]
  let U := normalized v hd
  let E := inclusiveEquiv v hd
  have hin (S : U.Inclusive) : inball v ∈ (E S).val ↔ Frame.insphere ∈ S.val := by
    rw [← inball_eq v]
    change (toPhysical v hd).toEmbedding Frame.insphere ∈
      S.val.map (toPhysical v hd).toEmbedding ↔ _
    simp
  let e₀ : {p : I × I // p.1 < p.2 ∧ (testBall v hd p.1).contacts (testBall v hd p.2)} ≃
      U.Touch := by
    have a (i j : I) : (testBall v hd i).contacts (testBall v hd j) ↔ U.δ i j = 0 :=
      (contacts_rescale hd _ _).trans (U.testBall_contact i j)
    exact ⟨fun p => ⟨p.1,p.2.1,(a _ _).mp p.2.2⟩, fun p => ⟨p.1,p.2.1,(a _ _).mpr p.2.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  let g : U.Touch → {S : Inclusive v // inball v ∈ S.val} :=
    fun e => ⟨E (U.with_in e),(hin _).mpr (U.with_in_incl e)⟩
  have hg : Function.Bijective g := by
    constructor
    · intro p q he
      exact U.with_in_injective (E.injective (congrArg Subtype.val he))
    rintro ⟨S,hS⟩
    obtain ⟨F,rfl⟩ := E.surjective S
    obtain ⟨k | e,rfl⟩ := U.full_surjective F
    · exact (U.without_in_excl k ((hin _).mp hS)).elim
    exact ⟨e,Subtype.ext rfl⟩
  refine ⟨e₀.trans (Equiv.ofBijective g hg), ?_⟩
  intro p d
  change d ∈ Finset.map (toPhysical v hd).toEmbedding (U.with_in (e₀ p)).val ↔ _
  simp only [Frame.with_in, Finset.map_insert, Finset.map_singleton, Finset.mem_insert,
    Finset.mem_singleton, show ∀ b, (toPhysical v hd).toEmbedding b = rescale v b from fun _ => rfl,
    inball_eq]
  rfl

/-- Unordered triples of actual balls. A fourth face contact is forbidden
for Strict and allowed for Inclusive. No corner assignment is prescribed. -/
theorem count (v : I → V) (hd : orientedVolume v ≠ 0) (B : I → Ball)
    (t : Tests v B) :
    Finite (Strict v) ∧ Finite (Inclusive v) ∧ h B ≤ 2 ∧
    Nat.card (Strict v) = 4 - 2 * h B ∧ Nat.card (Inclusive v) = 4 - h B ∧
    Nonempty (Inclusive v) ∧ (Nonempty (Strict v) ↔ h B < 2) := by
  rw [identify hd t]
  exact Raw.count hd

/-- All three rows of the count table occur. -/
theorem attainment (k : ℕ) (hk : k ≤ 2) :
    ∃ (v : I → V) (B : I → Ball), orientedVolume v ≠ 0 ∧ Tests v B ∧
      h B = k ∧ Nat.card (Strict v) = 4 - 2 * k ∧ Nat.card (Inclusive v) = 4 - k := by
  obtain ⟨v, hd, he, hs, hi⟩ := Raw.attainable k hk
  exact ⟨v, testBall v hd, hd, canonicalTests hd, he, hs, hi⟩

/-- One touching or overlapping pair suffices for a construction using
arithmetic and real square roots of nonnegative inputs. -/
theorem construction (v : I → V) (hd : orientedVolume v ≠ 0) (B : I → Ball)
    (t : Tests v B) (i j : I) (ij : i ≠ j) (hn : ¬ gap B i j) :
    ∃ S : Inclusive v, ∀ b ∈ S.val, Build v b.radius ∧ ∀ k, Build v (b.center k) := by
  rw [identify hd t] at hn
  exact Raw.construct hd ij hn

/-- At the four sign choices of (4,3,1) with positive product, none of
the solutions can be obtained by radicals. In each solution some radius
gives a root of the displayed octic after normalizing by the inradius 12/13. -/
theorem integer_tetrahedron :
    orientedVolume integers ≠ 0 ∧ (∃ B, Tests integers B ∧ disjoint B) ∧
    Nat.card (Strict integers) = 4 ∧ Nat.card (Inclusive integers) = 4 ∧
    obstruction integers ∧
    ∀ S : Inclusive integers, ∃ b ∈ S.val, octic (1 - b.radius / (12/13)) = 0 := by
  obtain ⟨hs, hi, hr⟩ := Disphenoid.integer_example
  refine ⟨?_, ?_, hs, hi, hr, ?_⟩
  · rw [← Disphenoid.coordinates]
    exact Disphenoid.T.atScale_volume 0 (by norm_num)
  · rw [← Disphenoid.coordinates]
    have hp : 0 < (12:ℝ)/13 := by norm_num
    have hd := Disphenoid.T.atScale_volume 0 hp
    refine ⟨_, canonicalTests hd, (Raw.apart_iff hd).mpr ?_⟩
    rw [Disphenoid.T.atScale_normed 0 hp]
    exact fun {_ _} hij => (Disphenoid.T.apart_iff _ _).mpr (Disphenoid.separation hij)
  · rw [← Disphenoid.coordinates]
    have hp : 0 < (12:ℝ)/13 := by norm_num
    let v := Disphenoid.T.atScale 0 (12/13)
    have hd : orientedVolume v ≠ 0 := Disphenoid.T.atScale_volume 0 hp
    have he : ∀ S : (normalized v hd).Inclusive,
        ∃ b ∈ S.val, octic (1 - b.radius) = 0 := by
      rw [show normalized v hd = Disphenoid.T from Disphenoid.T.atScale_normed 0 hp]
      exact Disphenoid.root_of_inclusive
    intro S
    obtain ⟨F, rfl⟩ := (inclusiveEquiv v hd).surjective S
    obtain ⟨b, hb, hz⟩ := he F
    refine ⟨rescale v b, Finset.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
    change octic (1 - radius v * b.radius / (12/13)) = 0
    rw [show radius v = 12/13 from Disphenoid.T.atScale_radius 0 hp, mul_div_cancel_left₀ _ hp.ne']
    exact hz

/-- The unscaled octic is irreducible over ℚ and has Galois group S₈. -/
theorem galois :
    Irreducible (octic (X : ℚ[X])) ∧
      Nonempty ((octic (X : ℚ[X])).Gal ≃* Equiv.Perm (Fin 8)) := by
  exact ⟨Disphenoid.octic_irreducible, Disphenoid.octic_group⟩

/-- In the disjoint-test regime there are rational counterexamples
arbitrarily close to the given vertices in their original coordinates. -/
theorem density (v : I → V) (hd : orientedVolume v ≠ 0) (B : I → Ball)
    (t : Tests v B) (hs : disjoint B) (ε : ℝ) (hε : 0 < ε) :
    ∃ (w : I → V) (C : I → Ball), orientedVolume w ≠ 0 ∧
      (∀ i, ‖w i - v i‖ < ε) ∧ (∀ i j, ∃ a : ℚ, (a : ℝ) = w i j) ∧
      Tests w C ∧ disjoint C ∧ Nat.card (Strict w) = 4 ∧
      Nat.card (Inclusive w) = 4 ∧ obstruction w := by
  rw [identify hd t] at hs
  obtain ⟨w, hw, ha, hq, hc, hx, hy, hz⟩ := Raw.dense hd hs hε
  exact ⟨w, testBall w hw, hw, ha, hq, canonicalTests hw, hc, hx, hy, hz⟩

end Steiner.Spheres
end
