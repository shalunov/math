import MedianLocal

/-
Recover all of Cube from a small set of geometric hypotheses. We use
the median operation only through its majority property on each side.
Even finite realization of orientation changes is derived here.
-/
namespace MedianCore
noncomputable section
open Finset
open scoped Classical

section Helly

variable {X I : Type*}

def Stable (m : X → X → X → X) (C : Set X) : Prop :=
  ∀ x y z, ((x ∈ C ∧ y ∈ C) ∨ (x ∈ C ∧ z ∈ C) ∨ (y ∈ C ∧ z ∈ C)) → m x y z ∈ C

lemma Stable.inter {m : X → X → X → X} {C D : Set X} (hC : Stable m C)
    (hD : Stable m D) : Stable m (C ∩ D) := by
  intro x y z h
  rcases h with ⟨hx,hy⟩|⟨hx,hz⟩|⟨hy,hz⟩
  · exact ⟨hC x y z (.inl ⟨hx.1,hy.1⟩), hD x y z (.inl ⟨hx.2,hy.2⟩)⟩
  · exact ⟨hC x y z (.inr (.inl ⟨hx.1,hz.1⟩)), hD x y z (.inr (.inl ⟨hx.2,hz.2⟩))⟩
  · exact ⟨hC x y z (.inr (.inr ⟨hy.1,hz.1⟩)), hD x y z (.inr (.inr ⟨hy.2,hz.2⟩))⟩

/-- Finite Helly property by reducing to intersections with the first set. -/
lemma median_helly (m : X → X → X → X) (x₀ : X) (F : Finset I) (C : I → Set X)
    (st : ∀ i ∈ F, Stable m (C i))
    (meet : ∀ i ∈ F, ∀ j ∈ F, ∃ x, x ∈ C i ∧ x ∈ C j) :
    ∃ x, ∀ i ∈ F, x ∈ C i := by
  induction F using Finset.strongInductionOn generalizing C with
  | _ F ih =>
    by_cases he : F = ∅
    · exact ⟨x₀, by simp [he]⟩
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr he
    have sub := erase_subset a F
    by_cases hJ : F.erase a = ∅
    · obtain ⟨p,hp,_⟩ := meet a ha a ha
      refine ⟨p, ?_⟩
      intro i hi
      by_cases h : i = a
      · exact h.symm ▸ hp
      have hh := mem_erase.mpr ⟨h,hi⟩
      simp [hJ] at hh
    have hpairs : ∀ i ∈ F.erase a, ∀ j ∈ F.erase a,
        ∃ p, p ∈ C a ∩ C i ∧ p ∈ C a ∩ C j := by
      intro i hi j hj
      obtain ⟨x,hxa,hxi⟩ := meet a ha i (sub hi)
      obtain ⟨y,hya,hyj⟩ := meet a ha j (sub hj)
      obtain ⟨z,hzi,hzj⟩ := meet i (sub hi) j (sub hj)
      have hp := st a ha x y z (.inl ⟨hxa,hya⟩)
      exact ⟨m x y z, ⟨hp, st i (sub hi) x y z (.inr (.inl ⟨hxi,hzi⟩))⟩,
        ⟨hp, st j (sub hj) x y z (.inr (.inr ⟨hyj,hzj⟩))⟩⟩
    obtain ⟨p,hp⟩ := ih _ (erase_ssubset ha) (fun i => C a ∩ C i)
      (fun i hi => (st a ha).inter (st i (sub hi))) hpairs
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hJ
    refine ⟨p, ?_⟩
    intro i hi
    by_cases h : i = a
    · subst i
      exact (hp j hj).1
    exact (hp i (mem_erase.mpr ⟨h,hi⟩)).2

end Helly

def Cross {X : Type*} (U V : Set X) : Prop :=
  (∃ z, z ∈ U ∧ z ∈ V) ∧ (∃ z, z ∈ U ∧ z ∉ V) ∧
  (∃ z, z ∉ U ∧ z ∈ V) ∧ (∃ z, z ∉ U ∧ z ∉ V)

/-- One component. In the graph application side h is a nontrivial
convex halfspace. S is the component distance with a proper finite
coloring at the radius S.r. The degree bound is used to obtain m. -/
structure Walls (X H : Type*) [PartialOrder H] where
  S : Scheme X
  D : ℕ
  m : ℕ
  rpos : 0 < S.r
  Dpos : 0 < D
  colored : ∀ x, S.color x < m
  side : H → Set X
  order : ∀ h k, h ≤ k ↔ side h ⊆ side k
  proper : ∀ h, ∃ x, x ∉ side h
  opp : H → H
  opposite : ∀ h x, x ∈ side (opp h) ↔ x ∉ side h
  med : X → X → X → X
  majority : ∀ h, Stable med (side h)
  ball : X → ℕ → Finset X
  mem_ball : ∀ x n y, y ∈ ball x n ↔ S.d x y ≤ n
  cut : X → X → Finset H
  mem_cut : ∀ x y h, h ∈ cut x y ↔ x ∈ side h ∧ y ∉ side h
  distance : ∀ x y, (cut x y).card = S.d x y
  rank : ∀ F : Finset H, (∀ h ∈ F, ∀ k ∈ F, h ≠ k → Cross (side h) (side k)) →
    F.card ≤ D

namespace Walls
variable {X H : Type*} [PartialOrder H] (W : Walls X H)

lemma invol (h : H) : W.opp (W.opp h) = h := by
  apply le_antisymm <;> rw [W.order] <;> intro x hx <;> simpa [W.opposite] using hx

lemma separate {h k : H} (hn : ¬ h ≤ k) : ∃ z, z ∈ W.side h ∧ z ∉ W.side k := by
  by_contra! hem
  exact hn ((W.order h k).mpr (fun _ hz => hem _ hz))

lemma crossing (x : X) (F : Finset H) (hin : ∀ h ∈ F, x ∈ W.side h)
    (hout : ∀ h ∈ F, ∀ k ∈ F, ∃ z, z ∉ W.side h ∧ z ∉ W.side k)
    (ha : Chains.Anti F) : F.card ≤ W.D := by
  apply W.rank
  intro h hh k hk hne
  have h1 : ¬ h ≤ k := fun hle => ha _ hh _ hk (lt_of_le_of_ne hle hne)
  have h2 : ¬ k ≤ h := fun hle => ha _ hk _ hh (lt_of_le_of_ne hle hne.symm)
  obtain ⟨z,hz1,hz2⟩ := W.separate h2
  exact ⟨⟨x,hin _ hh,hin _ hk⟩, W.separate h1, ⟨z,hz2,hz1⟩, hout _ hh _ hk⟩


/-- A finite perturbation of a principal orientation. Each reversed
side contributes one vertex that witnesses its complement. All but
finitely many original choices contain all of those vertices, so
their intersection can be used as one set in the Helly argument. -/
lemma realize (x : X) (F : Finset H) (hin : ∀ h ∈ F, x ∈ W.side h)
    (down : ∀ h ∈ F, ∀ k, x ∈ W.side k → k ≤ h → k ∈ F)
    (joint : ∀ h ∈ F, ∀ k ∈ F, ∃ z, z ∉ W.side h ∧ z ∉ W.side k) :
    ∃ p, ∀ h, x ∈ W.side h → (p ∈ W.side h ↔ h ∉ F) := by
  let witness (h : H) := (W.proper h).choose
  have outside (h : H) : witness h ∉ W.side h := (W.proper h).choose_spec
  let J := F.biUnion (fun h => W.cut x (witness h))
  have sub : F ⊆ J := by
    intro h hh
    exact mem_biUnion.mpr ⟨h,hh,(W.mem_cut _ _ _).mpr ⟨hin h hh,outside h⟩⟩
  have original (h : H) (hh : h ∈ J) : x ∈ W.side h := by
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hh
    exact ((W.mem_cut _ _ _).mp hk).1
  let V := {z : X | ∀ h, x ∈ W.side h → h ∉ J → z ∈ W.side h}
  have xV : x ∈ V := fun _ hx _ => hx
  have wV (k : H) (hk : k ∈ F) : witness k ∈ V := by
    intro h hx hn
    by_contra hbad
    exact hn (mem_biUnion.mpr ⟨k,hk,(W.mem_cut _ _ _).mpr ⟨hx,hbad⟩⟩)
  have stableV : Stable W.med V := by
    intro a b c hh h hx hn
    apply W.majority h a b c
    rcases hh with ⟨ha,hb⟩|⟨ha,hc⟩|⟨hb,hc⟩
    · exact .inl ⟨ha h hx hn,hb h hx hn⟩
    · exact .inr (.inl ⟨ha h hx hn,hc h hx hn⟩)
    · exact .inr (.inr ⟨hb h hx hn,hc h hx hn⟩)
  let C (h : H) := if h ∈ F then W.side (W.opp h) else W.side h
  have VC (h : H) (hh : h ∈ J) : ∃ z, z ∈ V ∧ z ∈ C h := by
    by_cases hr : h ∈ F
    · exact ⟨witness h,wV h hr,by simpa [C, hr, W.opposite] using outside h⟩
    · exact ⟨x, xV, by simpa [C,hr] using original h hh⟩
  have CC (h : H) (hh : h ∈ J) (k : H) (hk : k ∈ J) : ∃ z, z ∈ C h ∧ z ∈ C k := by
    by_cases hr : h ∈ F <;> by_cases kr : k ∈ F
    · simpa [C,hr,kr,W.opposite] using joint h hr k kr
    · obtain ⟨z,hz1,hz2⟩ := W.separate (show ¬ k ≤ h from
        fun hle => kr (down h hr k (original k hk) hle))
      exact ⟨z, by simp [C,hr,kr,W.opposite,hz1,hz2]⟩
    · obtain ⟨z,hz1,hz2⟩ := W.separate (show ¬ h ≤ k from
        fun hle => hr (down k kr h (original h hh) hle))
      exact ⟨z, by simp [C,hr,kr,W.opposite,hz1,hz2]⟩
    · exact ⟨x, by simp [C,hr,kr,original h hh,original k hk]⟩
  let B := insert V (J.image C)
  have st : ∀ S ∈ B, Stable W.med S := by
    intro S hS
    rcases mem_insert.mp hS with rfl|hS'
    · exact stableV
    obtain ⟨h,_,rfl⟩ := mem_image.mp hS'
    unfold C
    split <;> exact W.majority _
  have meet : ∀ S ∈ B, ∀ T ∈ B, ∃ z, z ∈ S ∧ z ∈ T := by
    intro S hS T hT
    rcases mem_insert.mp hS with rfl|hS' <;> rcases mem_insert.mp hT with rfl|hT'
    · exact ⟨x,xV,xV⟩
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp hT'
      exact VC k hk
    · obtain ⟨h,hh,rfl⟩ := mem_image.mp hS'
      obtain ⟨z,hz1,hz2⟩ := VC h hh
      exact ⟨z,hz2,hz1⟩
    · obtain ⟨h,hh,rfl⟩ := mem_image.mp hS'
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hT'
      exact CC h hh k hk
  obtain ⟨p,hp⟩ := median_helly W.med x B id st meet
  have pV : p ∈ V := hp V (mem_insert_self _ _)
  refine ⟨p, ?_⟩
  intro h hx
  by_cases hh : h ∈ J
  · have pc : p ∈ C h := hp _ (mem_insert_of_mem (mem_image_of_mem C hh))
    by_cases hr : h ∈ F <;> simpa [C,hr,W.opposite] using pc
  · exact iff_of_true (pV h hx hh) (fun hF => hh (sub hF))


lemma outside_distance (x : X) (h : H) : ∃ n, ∃ z, z ∉ W.side h ∧ W.S.d x z = n := by
  obtain ⟨z,hz⟩ := W.proper h
  exact ⟨_,z,hz,rfl⟩

def depth (x : X) (h : H) := Nat.find (W.outside_distance x h)

lemma nearest (x : X) (h : H) :
    ∃ z, z ∉ W.side h ∧ W.S.d x z = W.depth x h :=
  Nat.find_spec (W.outside_distance x h)

lemma depth_le (x : X) {h : H} {z : X} (hz : z ∉ W.side h) : W.depth x h ≤ W.S.d x z :=
  Nat.find_min' (W.outside_distance x h) ⟨z,hz,rfl⟩

lemma pos (x : X) (h : H) : 0 < W.depth x h ↔ x ∈ W.side h := by
  constructor
  · intro hd
    by_contra hn
    have hb := W.depth_le x hn
    rw [W.S.diag] at hb
    omega
  · intro hx
    obtain ⟨z,hz,hd⟩ := W.nearest x h
    rw [← hd, ← W.distance]
    exact card_pos.mpr ⟨h,(W.mem_cut _ _ _).mpr ⟨hx,hz⟩⟩

lemma lip (x y : X) (h : H) : W.depth x h ≤ W.depth y h + W.S.d x y := by
  obtain ⟨z,hz,hd⟩ := W.nearest y h
  exact (W.depth_le x hz).trans ((W.S.tri x y z).trans (by omega))

lemma strict {x : X} {h k : H} (hx : x ∈ W.side h) (hlt : h < k) :
    W.depth x h < W.depth x k := by
  obtain ⟨z,hz,hd⟩ := W.nearest x k
  obtain ⟨y,hy,hy'⟩ := W.separate hlt.not_ge
  let v := W.med x y z
  have hz' : z ∉ W.side h := fun hzh => hz ((W.order _ _).mp hlt.le hzh)
  have hv : v ∉ W.side h := (W.opposite _ _).mp
    (W.majority (W.opp h) x y z (.inr (.inr
      ⟨(W.opposite _ _).mpr hy',(W.opposite _ _).mpr hz'⟩)))
  have hkx := (W.order _ _).mp hlt.le hx
  have hvk := W.majority k x y z (.inl ⟨hkx,hy⟩)
  have sub : W.cut x v ⊂ W.cut x z := by
    constructor
    · intro t ht
      obtain ⟨htx,htv⟩ := (W.mem_cut _ _ _).mp ht
      exact (W.mem_cut _ _ _).mpr
        ⟨htx, fun htz => htv (W.majority t x y z (.inr (.inl ⟨htx,htz⟩)))⟩
    · intro hn
      exact ((W.mem_cut x v k).mp (hn ((W.mem_cut x z k).mpr ⟨hkx,hz⟩))).2 hvk
  have hc := card_lt_card sub
  rw [W.distance, W.distance, hd] at hc
  exact (W.depth_le x hv).trans_lt hc

def sides (x : X) (n : ℕ) := (W.ball x n).biUnion (W.cut x)

lemma mem_sides (x : X) (n : ℕ) (h : H) :
    h ∈ W.sides x n ↔ x ∈ W.side h ∧ W.depth x h ≤ n := by
  constructor
  · intro hh
    obtain ⟨z,hz,hs⟩ := mem_biUnion.mp hh
    obtain ⟨hx,ho⟩ := (W.mem_cut _ _ _).mp hs
    exact ⟨hx,(W.depth_le x ho).trans ((W.mem_ball _ _ _).mp hz)⟩
  · rintro ⟨hx, hd⟩
    obtain ⟨z,hz,he⟩ := W.nearest x h
    exact mem_biUnion.mpr ⟨z,(W.mem_ball _ _ _).mpr (he.trans_le hd),
      (W.mem_cut _ _ _).mpr ⟨hx,hz⟩⟩


def orient (t : X) (h : H) := if t ∈ W.side h then h else W.opp h

lemma orient_back {x : X} {h : H} (t : X) (hx : x ∈ W.side h) :
    W.orient x (W.orient t h) = h := by
  by_cases ht : t ∈ W.side h <;> simp [orient,ht,hx,W.opposite,W.invol]

def sep (t x y : X) := (W.cut x y).image (W.orient t)

lemma mem_sep (t x y : X) (h : H) :
    h ∈ W.sep t x y ↔ t ∈ W.side h ∧ ¬(x ∈ W.side h ↔ y ∈ W.side h) := by
  constructor
  · intro hh
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hh
    obtain ⟨hx,hy⟩ := (W.mem_cut _ _ _).mp hk
    by_cases ht : t ∈ W.side k <;> simp [orient,ht,hx,hy,W.opposite]
  · rintro ⟨ht,hn⟩
    apply mem_image.mpr
    by_cases hx : x ∈ W.side h
    · have hy : y ∉ W.side h := fun hy => hn (iff_of_true hx hy)
      exact ⟨h,(W.mem_cut _ _ _).mpr ⟨hx,hy⟩,by simp [orient,ht]⟩
    · have hy : y ∈ W.side h := by by_contra hy; exact hn (iff_of_false hx hy)
      exact ⟨W.opp h,(W.mem_cut _ _ _).mpr
        ⟨(W.opposite _ _).mpr hx,fun hy' => (W.opposite _ _).mp hy' hy⟩,
        by simp [orient,ht,W.opposite,W.invol]⟩

lemma sep_card (t x y : X) : (W.sep t x y).card = W.S.d x y := by
  rw [sep, ← W.distance]
  apply card_image_of_injOn
  intro h hh k hk he
  have hx := ((W.mem_cut _ _ _).mp hh).1
  have kx := ((W.mem_cut _ _ _).mp hk).1
  exact (W.orient_back t hx).symm.trans ((congrArg (W.orient x) he).trans (W.orient_back t kx))

def cube : Cube X H where
  S := W.S
  D := W.D
  m := W.m
  rpos := W.rpos
  Dpos := W.Dpos
  colored := W.colored
  inside := fun x h => x ∈ W.side h
  up := fun {_ _ _} hx hle => (W.order _ _).mp hle hx
  opp := W.opp
  opposite := fun x h => W.opposite h x
  depth := W.depth
  pos := W.pos
  lip := W.lip
  strict := W.strict
  ball := W.ball
  mem_ball := W.mem_ball
  sides := W.sides
  mem_sides := W.mem_sides
  sep := W.sep
  mem_sep := W.mem_sep
  sep_card := W.sep_card
  crossing := W.crossing
  realize := W.realize

/-- Version using just wall distance, finite balls, bounded crossing
rank, the ternary majority operation, the coloring and close rows. -/
theorem bounded_multiplicity (A : W.cube.Rows) :
    ∃ a : X → X, A.Anchors a ∧
      (∀ y z, a y = a z → W.S.d y z ≤ 2 * (W.D * W.cube.T + W.S.r)) ∧
      (∀ x, ((W.ball x W.S.r).image a).card ≤ Cube.Rows.multiplicity W.D) :=
  Cube.Rows.local_partition W.cube A

end Walls
end
end MedianCore

