import IUCovers
/-!
A finite proper Borel coloring for every graph power.
Countably many test classes are recolored in order, retaining the
color already assigned to any earlier class.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}
open Weiss MeasureTheory
open scoped ENat
variable [MeasurableSpace X]

variable [StandardBorelSpace X] {r m : ℕ}

def Proper (G : SimpleGraph X) (r : ℕ) (c : X → ℕ) :=
  ∀ x y, c x = c y → Near G r x y → x = y

theorem countColors (B : BG G) (r : ℕ) :
    ∃ p : X → ℕ, Measurable p ∧ Proper G r p := by
  obtain ⟨C,mC,rich⟩ := Tests.patterns X
  let test (i : ℕ) (x : X) := C i x = true ∧ ¬∃ y, Near G r x y ∧ C i y = true ∧ x ≠ y
  have t (i : ℕ) : Borel (test i) := by
    have l : Borel (fun x => C i x = true) := measurableSet_eq_fun (mC i) measurable_const
    refine l.and (Borel.not ?_)
    exact Quant.ex B.quant measurable_id
      (P:=fun x y => Near G r x y ∧ C i y = true ∧ x ≠ y)
      (fun _ _ e => near_reach e.1)
      (Borel.and (B.near r) ((l.comp measurable_snd).and (Borel.not borel_equal)))
  have a (x : X) : ∃ i, test i x := by
    obtain ⟨i,hi⟩ := rich _ (B.finite_ball r x) (fun z => decide (x = z))
    refine ⟨i,by simpa using hi x (near_self _ _ _),?_⟩
    rintro ⟨y,hy,hc,hn⟩
    have := hi y hy
    simp [hc,hn] at this
  obtain ⟨p,mp,hp⟩ := chooseIndex t a
  refine ⟨p,mp,?_⟩
  intro x y eq n
  exact by_contradiction (fun e => (hp x).2 ⟨y,n,eq.symm ▸ (hp y).1,e⟩)

namespace Paint
variable {p : X → ℕ}

def Law (G : SimpleGraph X) (r m : ℕ) (p : X → ℕ) (i : ℕ) (c : X → ℕ) (d : X → ℕ) :=
  (∀ x, p x ≠ i → d x = c x) ∧ ∀ x, p x = i →
    d x ≤ m ∧ ∀ y, Near G r x y → p y < i → d x ≠ c y

theorem step (B : BG G) (cap : ∀ x, (B.ball r x).card ≤ m)
    (mp : Measurable p) (i : ℕ) (c : X → ℕ) (mc : Measurable c) :
    ∃ d : X → ℕ, Measurable d ∧ Law G r m p i c d := by
  let good (j : ℕ) (x : X) := j ≤ m ∧ ¬∃ y, Near G r x y ∧ p y < i ∧ j = c y
  have mg (j : ℕ) : Borel (good j) := by
    refine (borel_const _).and (Borel.not ?_)
    exact Quant.ex B.quant measurable_id
      (P:=fun x y => Near G r x y ∧ p y < i ∧ j = c y)
      (fun _ _ e => near_reach e.1)
      (Borel.and (B.near r) (Borel.and
        (measurableSet_lt (mp.comp measurable_snd) measurable_const)
        (measurableSet_eq_fun measurable_const (mc.comp measurable_snd))))
  have ok (x : X) : ∃ j, good j x := by
    have h : ¬ range (m+1) ⊆ (B.ball r x).image c := by
      intro s
      have h' := (card_le_card s).trans (card_image_le.trans (cap x))
      rw [card_range] at h'
      omega
    obtain ⟨j,hj,hj'⟩ := not_subset.mp h
    exact ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),fun ⟨y,e,_,q⟩ =>
      hj' (mem_image.mpr ⟨y,B.ball_iff.mpr e,q.symm⟩)⟩
  obtain ⟨f,mf,hf⟩ := chooseIndex mg ok
  refine ⟨fun x => if p x = i then f x else c x,
    Measurable.ite (measurableSet_eq_fun mp measurable_const) mf mc,
    fun _ e => ite_eq_right e,?_⟩
  intro x hx
  simp only [ite_eq_left hx]
  exact ⟨(hf x).1,fun y l e t => (hf x).2 ⟨y,l,e,t⟩⟩

theorem generate (B : BG G) (cap : ∀ x, (B.ball r x).card ≤ m)
    (mp : Measurable p) :
    ∃ f : ℕ → X → ℕ, (∀ i, Measurable (f i)) ∧
      ∀ i, Law G r m p i (f i) (f (i+1)) := by
  let Y := {f : X → ℕ // Measurable f}
  have e (i : ℕ) (c : Y) : ∃ d : Y, Law G r m p i c.val d.val := by
    obtain ⟨d,md,h⟩ := step B cap mp i c.val c.property
    exact ⟨⟨d,md⟩,h⟩
  choose s hs using e
  let a (n : ℕ) := Nat.rec (motive:=fun _ => Y) ⟨fun _ => 0, measurable_const⟩ s n
  exact ⟨fun i => (a i).val, fun i => (a i).property, fun i => hs i (a i)⟩

end Paint

theorem palette (B : BG G) (bd : DegreeBound G) (r : ℕ) :
    ∃ (m : ℕ) (c : X → ℕ), Measurable c ∧ (∀ x, c x < m) ∧ Proper G r c := by
  obtain ⟨p,mp,hp⟩ := countColors B r
  obtain ⟨m,cap⟩ := B.uniform bd r
  obtain ⟨f,mf,hf⟩ := Paint.generate B cap mp
  let c (x : X) := f (p x+1) x
  have mc : Measurable c := by
    have h : Measurable (fun z : X × ℕ => f (z.2+1) z.1) :=
      measurable_from_prod_countable_left (fun j => mf (j+1))
    exact h.comp (measurable_id.prodMk mp)
  have stable (x) (i : ℕ) (hi : p x < i) : f i x = c x := by
    induction i,hi using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact ((hf j).1 x (by omega)).trans ih
  have diff (x y) (l : p y < p x) (a : Near G r x y) : c x ≠ c y := by
    have e := ((hf (p x)).2 x rfl).2 y a l
    rw [stable y _ l] at e
    exact e
  refine ⟨m+1,c,mc,fun x => Nat.lt_succ_of_le (((hf (p x)).2 x rfl).1),?_⟩
  intro x y e t
  rcases lt_trichotomy (p x) (p y) with h|h|h
  · exact (diff y x h (near_symm t) e.symm).elim
  · exact hp x y h t
  · exact (diff x y h t e).elim

end IUMedian
