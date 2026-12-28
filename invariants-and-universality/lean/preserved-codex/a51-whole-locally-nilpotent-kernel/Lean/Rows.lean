module

public import Centers
public import Weighted

/-!
Measurable selection of the weighted rounding on each finite chart.
The Borel tests count points via injective lists of orbit witnesses.
-/
@[expose] public section
noncomputable section
namespace Weiss.Ordered

open Classical Set
open scoped Pointwise

variable {G X C T : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    [Countable G] [StandardBorelSpace X] {A V : Set X} {q : ℕ}
    {D : Alphabet G} {P Q : Tile G X}

theorem countFibers (ha : BorelAction G X) (W : X → Set X)
    (m : ∀ g : G, Borel fun z => g • z ∈ W z)
    (sub : ∀ z, ∀ x ∈ W z, Orbit G z x) (fin : ∀ z, (W z).Finite) :
    Fibers fun z => (W z).ncard := by
  have ge (n : ℕ) : Borel fun z => n ≤ (W z).ncard := by
    have inj (g : Fin n → G) : Borel fun z => Function.Injective fun i => g i • z :=
      borel_all fun i => borel_all fun j =>
        (borel_equal.pull (ha (g i)) (ha (g j))).imp (borel_const (i = j))
    refine (borel_ex fun g : Fin n → G => (inj g).and (borel_all fun i => m (g i))).congr ?_
    intro z
    constructor
    · rintro ⟨g,u,h⟩
      have a := ncard_le_ncard_of_injOn (s := (univ : Set (Fin n)))
        (fun i => g i • z) (fun i _ => h i) u.injOn (fin z)
      rwa [ncard_univ,Nat.card_fin] at a
    intro h
    let _ := (fin z).fintype
    obtain ⟨f⟩ : Nonempty (Fin n ↪ W z) := Function.Embedding.nonempty_of_card_le
      (by rwa [Fintype.card_fin, Set.fintypeCard_eq_ncard])
    choose g hg using fun i => sub z (f i).val (f i).property
    exact ⟨g,fun i j a => f.injective (Subtype.ext ((hg i).symm.trans (a.trans (hg j)))),
      fun i => (hg i).symm ▸ (f i).property⟩
  intro n
  exact ((ge n).and (ge (n+1)).not).congr fun _ => by dsimp only; omega

variable [Fintype T] [Fintype C]

def RowBound (U : Set X) (B : T → X → X) (mark : T → C → X → Prop)
    (w : T → ℚ) (H : ℕ) (f : X → C) (t : T) (c : C) (y : X) :=
  w t * ({x | x ∈ U ∧ f x = c ∧ B t x = y ∧ mark t c x}.ncard : ℚ) ≤
  w t * ({x | x ∈ U ∧ B t x = y ∧ mark t c x}.ncard : ℚ) / Fintype.card C + 4 * H

omit [MeasurableSpace X] [StandardBorelSpace X] [Fintype T] in
theorem row_subset {S : Set X} {B : T → X → X} {mark : T → C → X → Prop}
    {w : T → ℚ} {H : ℕ} {f g : X → C} {t : T} {c : C} {y : X}
    (h : RowBound V B mark w H f t c y)
    (sub : V ⊆ S) (full : ∀ x ∈ S, B t x = y → x ∈ V)
    (same : ∀ x ∈ V, B t x = y → (g x = c ↔ f x = c)) :
    RowBound S B mark w H g t c y := by
  have m : {x | x ∈ S ∧ g x = c ∧ B t x = y ∧ mark t c x} =
      {x | x ∈ V ∧ f x = c ∧ B t x = y ∧ mark t c x} := by
    ext x
    exact ⟨fun ⟨a,k,r,d⟩ => ⟨full _ a r,(same _ (full _ a r) r).mp k,r,d⟩,
      fun ⟨a,k,r,d⟩ => ⟨sub a,(same _ a r).mpr k,r,d⟩⟩
  have d : {x | x ∈ S ∧ B t x = y ∧ mark t c x} =
      {x | x ∈ V ∧ B t x = y ∧ mark t c x} := by
    ext x
    exact ⟨fun ⟨a,r,d⟩ => ⟨full _ a r,r,d⟩,fun ⟨a,r,d⟩ => ⟨sub a,r,d⟩⟩
  rwa [RowBound,m,d]

omit [MeasurableSpace X] [StandardBorelSpace X] [Fintype T] in
theorem row_empty {B : T → X → X} {mark : T → C → X → Prop}
    {w : T → ℚ} {H : ℕ} {f : X → C} {t : T} {c : C} {y : X}
    (empty : ¬∃ x ∈ V, B t x = y) : RowBound V B mark w H f t c y := by
  have z : {x | x ∈ V ∧ f x = c ∧ B t x = y ∧ mark t c x} = ∅ :=
    eq_empty_of_forall_notMem fun x h => empty ⟨x,h.1,h.2.2.1⟩
  have u : {x | x ∈ V ∧ B t x = y ∧ mark t c x} = ∅ :=
    eq_empty_of_forall_notMem fun x h => empty ⟨x,h.1,h.2.1⟩
  simp [RowBound,z,u]

theorem row_borel (ha : BorelAction G X)
    {U : X → Set X} (mu : ∀ g : G, Borel fun z => g • z ∈ U z)
    (fu : ∀ z, (U z).Finite) (su : ∀ z, ∀ x ∈ U z, Orbit G z x)
    {B : T → X → X} (mb : ∀ t, Measurable (B t)) (ob : ∀ t x, Orbit G x (B t x))
    {mark : T → C → X → Prop} (mm : ∀ t c, Borel (mark t c))
    (w : T → ℚ) (H : ℕ) {f : X → C} (mf : Fibers f) :
    Borel fun z => ∀ t c y, RowBound (U z) B mark w H f t c y := by
  have rel (t : T) (c : C) (g : G) : Borel fun z => RowBound (U z) B mark w H f t c (g • z) := by
    have a (j : G) : Borel fun z => B t (j • z) = g • z ∧ mark t c (j • z) :=
      (borel_equal.pull ((mb t).comp (ha j)) (ha g)).and ((mm t c).comp (ha j))
    have l := countFibers ha (fun z => {x | x ∈ U z ∧ f x = c ∧ B t x = g • z ∧ mark t c x})
      (fun j => (mu j).and (((mf c).comp (ha j)).and (a j))) (fun _ _ v => su _ _ v.1)
      (fun z => (fu z).subset (fun _ h => h.1))
    have r := countFibers ha (fun z => {x | x ∈ U z ∧ B t x = g • z ∧ mark t c x})
      (fun j => (mu j).and (a j)) (fun _ _ v => su _ _ v.1)
      (fun z => (fu z).subset (fun _ h => h.1))
    let test (v : ℕ × ℕ) := w t*v.1 ≤ w t*v.2 / Fintype.card C + 4 * H
    refine (borel_ex fun v => ((l.pair r) v).and (borel_const (test v))).congr ?_
    intro z
    simp [test, RowBound]
  refine (borel_all fun t => borel_all fun c => borel_all (rel t c)).congr ?_
  intro z
  refine ⟨fun h t c y => ?_,fun h t c g => h t c (g • z)⟩
  by_cases a : ∃ x ∈ U z, B t x = y
  · obtain ⟨x,hx,rfl⟩ := a
    obtain ⟨g,e⟩ := (orbit_equiv G X).trans (su z x hx) (ob t x)
    rw [← e]
    exact h t c g
  exact row_empty a

namespace Board

variable [Nonempty C] (b : Board D A q P Q)

def chunk (V : Set X) (z : X) := {x | x ∈ V ∧ b.chart 0 x = z}

omit [Countable G] [StandardBorelSpace X] in
theorem chunkSmall (L : Names b.W X) (z : X) (v : Fin L.size) :
    {x | x ∈ b.chunk V z ∧ L.tag (P.cut x) = v}.ncard ≤ P.size := by
  let S := {x | x ∈ b.chunk V z ∧ L.tag (P.cut x) = v}
  by_cases h : S.Nonempty
  · obtain ⟨y,hy⟩ := h
    have aux (x) (hx : x ∈ S) : Step b.W z (P.cut x) := by
      rw [← hx.1.2]
      exact b.named (by unfold InRange; omega) x
    exact ((P.bound (P.cut y)).sub (fun x hx =>
      L.sep (aux x hx) (aux y hy) (hx.2.trans hy.2.symm))).2
  change S.ncard ≤ _
  rw [not_nonempty_iff_eq_empty.mp h,ncard_empty]
  exact Nat.zero_le _

theorem roundHere (ha : BorelAction G X) (mv : MeasurableSet V) (sv : V ⊆ A)
    {B : T → X → X} (mb : ∀ t, Measurable (B t)) (ob : ∀ t x, Orbit G x (B t x))
    (aligned : ∀ x ∈ V, ∀ y ∈ V, ∀ t, B t x = B t y → b.chart 0 x = b.chart 0 y)
    {mark : T → C → X → Prop} (mm : ∀ t c, Borel (mark t c))
    {w : T → ℚ} (hw : ∀ t, 0 < w t) (budget : ∑ t, w t ≤ 2) :
    ∃ f : X → C, Fibers f ∧ (∀ x ∈ V, ∀ y ∈ V, P.cut x = P.cut y → f x = f y) ∧
      ∀ t c y, RowBound V B mark w P.size f t c y := by
  obtain ⟨L⟩ := names ha b.Wfin
  let name (x : X) := L.tag (P.cut x)
  let Works (z : X) (r : Fin L.size → C) :=
    ∀ t c y, RowBound (b.chunk V z) B mark w P.size (fun x => r (name x)) t c y
  have h0 : InRange q 0 := by unfold InRange; omega
  have fu (z) : (b.chunk V z).Finite :=
    (b.small h0 z).subset (fun _ h => h.2)
  have mu (g : G) : Borel fun z => g • z ∈ b.chunk V z :=
    Borel.and (ha g mv) (borel_equal.pull ((b.meas _).comp (ha g)) measurable_id)
  have su (z : X) (x : X) (h : x ∈ b.chunk V z) : Orbit G z x := by
    rw [← h.2]
    exact (b.near _ h0 x).flip.orbit
  have m (r : Fin L.size → C) : Borel fun z => Works z r :=
    row_borel ha mu fu su mb ob mm w P.size ((L.borel.comp P.measurable).map r)
  have ex (z) : ∃ r, Works z r := by
    let _ := (fu z).fintype
    exact Weighted.targets name mark w B hw budget P.pos (b.chunkSmall L z)
  obtain ⟨f,mf,good,_⟩ := chooseCode m ex
  let u (x : X) := f (b.chart 0 x) (name x)
  have h : Fibers u :=
    ((mf.comp (b.meas 0)).pair (L.borel.comp P.measurable)).map fun a => a.1 a.2
  refine ⟨u,h,?_,?_⟩
  · intro x hx y hy e
    unfold u name
    rw [e,b.part _ (sv hx) _ (sv hy) e 0 h0]
  intro t c y
  by_cases a : ∃ x ∈ V, B t x = y
  · obtain ⟨x,hx,rfl⟩ := a
    refine row_subset (good (b.chart 0 x) t c _) (fun _ h => h.1) ?_ ?_
    · exact fun z hz e => ⟨hz,aligned z hz x hx t e⟩
    intro z hz _
    unfold u
    rw [hz.2]
  exact row_empty a

end Board
end Weiss.Ordered
end
end
