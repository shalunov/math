import IUAllInj

/-!
# The least ordinal without a ground injection into a given set

Well-order the internal power set of X. A diagonal subset of X shows
that the resulting ordinal D cannot inject into X in the model. The
internal power set of D × X bounds all the witnesses needed to separate
the initial segment of D whose members inject into X.

For relations that are total and reverse unique, the same well-ordering
axiom and bounded Separation select the least available value.
-/

set_option autoImplicit false
noncomputable section
namespace IU1081
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet IU1082 IU1082.Conventional

def Successor (M X k : ZFSet.{0}) : Prop :=
  k ∈ M ∧ k.IsOrdinal ∧ (¬∃ F ∈ M, Inj k X F) ∧ ∀ a ∈ k, ∃ F ∈ M, Inj a X F

def cardinalSentences : List Formula := [wellOrderAxiom]

theorem cardinalClosed (s : Formula) (hs : s ∈ cardinalSentences) : s.Scoped 0 := by
  obtain rfl := List.mem_singleton.mp hs
  exact wellOrderClosed

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:25 " ⟹ₘ " => implies

namespace InternalCardinal

def arg (i : ℕ) : Tm := fun n => .var (n + i)

variable {M D K X Y F G R : ZFSet.{0}} (B : BoundedOps M)

def Chosen (X D R G x y : ZFSet.{0}) : Prop :=
  pair x y ∈ R ∧ ∃ i ∈ D, pair y i ∈ G ∧
    ∀ j ∈ i, ∀ z ∈ X, pair z j ∈ G → pair x z ∉ R

def chosenF (X D R G x y : Tm) : Fm :=
  pack x y ∊ₘ R ∧ₘ Eb D fun i => pack y i ∊ₘ G ∧ₘ
    Ab i fun j => Ab X fun z => pack z j ∊ₘ G ⟹ₘ negation (pack x z ∊ₘ R)

def choiceF : Formula :=
  (Eb (arg 1) fun x => Eb (arg 2) fun y =>
    arg 0 ≐ₘ pack x y ∧ₘ chosenF (arg 2) (arg 3) (arg 4) (arg 5) x y) 0

theorem choose_one (od : D.IsOrdinal) (g : Inj X D G) {x : ZFSet.{0}}
    (ht : ∃ y ∈ X, pair x y ∈ R) : ∃ y ∈ X, Chosen X D R G x y := by
  let S : Set ZFSet.{0} := {i | i ∈ D ∧ ∃ y ∈ X, pair y i ∈ G ∧ pair x y ∈ R}
  have hs : S.Nonempty := by
    obtain ⟨y, hy, he⟩ := ht
    obtain ⟨i, hi, hg⟩ := g.1 _ hy
    exact ⟨i, hi, y, hy, hg, he⟩
  obtain ⟨i, ⟨hi, y, hy, hg, he⟩, hmin⟩ := ZFSet.mem_wf.has_min S hs
  refine ⟨y, hy, he, i, hi, hg, ?_⟩
  intro j hj z hz hgj hr
  exact hmin j ⟨od.mem_trans hj hi, z, hz, hgj, hr⟩ hj

theorem chosen_unique (od : D.IsOrdinal) (g : Inj X D G) {x y z : ZFSet.{0}}
    (hy : y ∈ X) (hz : z ∈ X)
    (h : Chosen X D R G x y) (h' : Chosen X D R G x z) : y = z := by
  obtain ⟨ey, i, hi, ei, mi⟩ := h
  obtain ⟨ez, j, hj, ej, mj⟩ := h'
  rcases (od.mem hi).mem_trichotomous (od.mem hj) with hij | rfl | hji
  · exact (mj i hij y hy ei ey).elim
  · exact g.2.2 i hi y hy z hz ei ej
  · exact (mi j hji z hz ej ez).elim

end InternalCardinal

open InternalCardinal

theorem select_injection {M : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)
    (B : BoundedOps M) (hw : wellOrderAxiom.Realize M []) {K X R : ZFSet.{0}}
    (hk : K ∈ M) (hx : X ∈ M) (hr : R ∈ M)
    (tot : ∀ x ∈ K, ∃ y ∈ X, pair x y ∈ R)
    (rev : ∀ y ∈ X, ∀ x ∈ K, ∀ z ∈ K, pair x y ∈ R → pair z y ∈ R → x = z) :
    ∃ F ∈ M, Inj K X F ∧ F ⊆ R := by
  obtain ⟨D, hd, od, G, hg, g, _⟩ := wellOrder_of_realize P hM hw hx
  let q := fun e => ∃ x ∈ K, ∃ y ∈ X, e = pair x y ∧ Chosen X D R G x y
  let F := ZFSet.sep q (prod K X)
  have hF : F ∈ M := B.transfer choiceF (by decide) [K, X, D, R, G]
    (by simp [hk, hx, hd, hr, hg]) (B.prod hk hx) q (fun _ _ => Iff.rfl)
  have sel {x y : ZFSet.{0}} (he : pair x y ∈ F) : Chosen X D R G x y := by
    obtain ⟨a, _, b, _, e, c⟩ := (mem_sep.mp he).2
    obtain ⟨rfl, rfl⟩ := pair_inj.mp e
    exact c
  refine ⟨F,hF,⟨?_,?_,?_⟩,?_⟩
  · intro x h
    obtain ⟨y, hy, c⟩ := choose_one od g (tot _ h)
    exact ⟨y, hy, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨h, hy⟩, x, h, y, hy, rfl, c⟩⟩
  · exact fun _ _ _ hy _ hz e f => chosen_unique od g hy hz (sel e) (sel f)
  · exact fun y hy x h z hz e f => rev y hy x h z hz (sel e).1 (sel f).1
  · intro e he
    obtain ⟨x,_,y,_,rfl,c⟩ := (mem_sep.mp he).2
    exact c.1

namespace InternalCardinal

variable {M X Y D F : ZFSet.{0}} (B : BoundedOps M)

/-- A restriction of the domain needs no change to the representing relation. -/
theorem restrict {A : ZFSet.{0}} (sub : A ⊆ D) (f : Inj D X F) : Inj A X F :=
  ⟨fun x hx => f.1 x (sub hx), fun x hx => f.2.1 x (sub hx),
    fun y hy x hx z hz => f.2.2 y hy x (sub hx) z (sub hz)⟩

def boundedF : Formula := (Eb (arg 1) fun g => injF (arg 0) (arg 2) g) 0

include B in
theorem initial_segment (hx : X ∈ M) (hd : D ∈ M) (od : D.IsOrdinal) :
    ∃ k ∈ M, ∀ a, a ∈ k ↔ a ∈ D ∧ ∃ G ∈ M, Inj a X G := by
  have hp := B.prod hd hx
  obtain ⟨U, hu, u⟩ := B.power _ hp
  let q := fun a => ∃ G ∈ M, Inj a X G
  suffices ZFSet.sep q D ∈ M from ⟨_, this, fun _ => mem_sep⟩
  refine B.transfer boundedF (by decide) [U, X] (by simp [hu, hx]) hd q ?_
  intro a ha
  change (∃ G ∈ U, Inj a X G) ↔ ∃ G ∈ M, Inj a X G
  constructor
  · rintro ⟨G, hg, g⟩
    exact ⟨G, B.transitive.mem_trans hg hu, g⟩
  · rintro ⟨G, hg, g⟩
    let H := ZFSet.sep (fun z => z ∈ G) (prod D X)
    have hH : H ∈ M := B.transfer (.mem (.var 0) (.var 1)) (by decide)
      [G] (by simp [hg]) hp _ (fun _ _ => Iff.rfl)
    have hs : H ⊆ prod D X := fun _ he => (mem_sep.mp he).1
    have sub : H ⊆ G := fun _ he => (mem_sep.mp he).2
    refine ⟨H, (u _ hH).mpr hs, ?_, ?_, ?_⟩
    · intro x h
      obtain ⟨y, hy, he⟩ := g.1 _ h
      exact ⟨y, hy, mem_sep.mpr ⟨pair_mem_prod.mpr ⟨od.mem_trans h ha, hy⟩, he⟩⟩
    · exact fun x h y hy z hz e w => g.2.1 x h y hy z hz (sub e) (sub w)
    · exact fun y hy x h z hz e w => g.2.2 y hy x h z hz (sub e) (sub w)

def diagonalF : Formula :=
  (Eb (arg 1) fun y => Eb (arg 2) fun d =>
    pack y d ∊ₘ arg 3 ∧ₘ pack d (arg 0) ∊ₘ arg 4 ∧ₘ negation (arg 0 ∊ₘ y)) 0

include B in
theorem diagonal (hx : X ∈ M) (hy : Y ∈ M) (power : ∀ z ∈ M, z ∈ Y ↔ z ⊆ X)
    (hd : D ∈ M) (hf : F ∈ M) (f : Inj Y D F) : ¬∃ G ∈ M, Inj D X G := by
  rintro ⟨G, hg, g⟩
  let p := fun x => ∃ y ∈ Y, ∃ d ∈ D, pair y d ∈ F ∧ pair d x ∈ G ∧ x ∉ y
  let A := ZFSet.sep p X
  have ha : A ∈ M := B.transfer diagonalF (by decide) [Y, D, F, G]
    (by simp [hy, hd, hf, hg]) hx p (fun _ _ => Iff.rfl)
  have hA : A ∈ Y := (power A ha).mpr fun _ he => (mem_sep.mp he).1
  obtain ⟨d, h, e⟩ := f.1 _ hA
  obtain ⟨x, h', e'⟩ := g.1 _ h
  have notin : x ∉ A := by
    intro hin
    obtain ⟨y, hy', a, ha', ef, eg, hn⟩ := (mem_sep.mp hin).2
    obtain rfl := g.2.2 x h' a ha' d h eg e'
    have eq := f.2.2 _ ha' y hy' A hA ef e
    exact hn (eq.symm ▸ hin)
  exact notin (mem_sep.mpr ⟨h', A, hA, d, h, e, e', notin⟩)

def converseF : Formula :=
  (Eb (arg 1) fun d => Eb (arg 2) fun y =>
    arg 0 ≐ₘ pack d y ∧ₘ pack y d ∊ₘ arg 3) 0

include B in
theorem converse (hd : D ∈ M) (hy : Y ∈ M) (hf : F ∈ M) (f : Inj Y D F)
    (onto : ∀ d ∈ D, ∃ y ∈ Y, pair y d ∈ F) : ∃ G ∈ M, Inj D Y G := by
  let p := fun e => ∃ d ∈ D, ∃ y ∈ Y, e = pair d y ∧ pair y d ∈ F
  let G := ZFSet.sep p (prod D Y)
  have hg : G ∈ M := B.transfer converseF (by decide) [D, Y, F]
    (by simp [hd, hy, hf]) (B.prod hd hy) p (fun _ _ => Iff.rfl)
  have flip {d y : ZFSet.{0}} (e : pair d y ∈ G) : pair y d ∈ F := by
    obtain ⟨a, _, b, _, eq, he⟩ := (mem_sep.mp e).2
    obtain ⟨rfl, rfl⟩ := pair_inj.mp eq
    exact he
  refine ⟨G, hg, ?_, ?_, ?_⟩
  · intro d h
    obtain ⟨y, h', e⟩ := onto _ h
    exact ⟨y, h', mem_sep.mpr ⟨pair_mem_prod.mpr ⟨h, h'⟩, d, h, y, h', rfl, e⟩⟩
  · exact fun d h y h' z hz e w => f.2.2 d h y h' z hz (flip e) (flip w)
  · exact fun y h d h' a ha e w => f.2.1 y h d h' a ha (flip e) (flip w)

end InternalCardinal

theorem hartogs_of_sentences {M : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)
    (B : BoundedOps M) (h : ∀ s ∈ cardinalSentences, s.Realize M [])
    {X : ZFSet.{0}} (hx : X ∈ M) :
    ∃ k, Successor M X k ∧ ∃ Y ∈ M, (∀ z ∈ M, z ∈ Y ↔ z ⊆ X) ∧ ∃ F ∈ M, Inj k Y F := by
  obtain ⟨Y, hy, power⟩ := B.power _ hx
  obtain ⟨D, hd, od, F, hf, f, onto, _⟩ := wellOrder_of_realize P hM (h _ (.head _)) hy
  have big := diagonal B hx hy power hd hf f
  obtain ⟨k, hk, spec⟩ := initial_segment B hx hd od
  have sub : k ⊆ D := fun _ ha => ((spec _).mp ha).1
  have small : ∀ a ∈ k, ∃ G ∈ M, Inj a X G := fun _ ha => ((spec _).mp ha).2
  have ok : k.IsOrdinal := by
    apply isOrdinal_iff_forall_mem_isOrdinal.mpr
    refine ⟨?_, fun _ ha => od.mem (sub ha)⟩
    intro a ha b hb
    obtain ⟨G, hg, g⟩ := small _ ha
    exact (spec b).mpr ⟨od.mem_trans hb (sub ha),
      G, hg, InternalCardinal.restrict ((od.mem (sub ha)).subset_of_mem hb) g⟩
  have no : ¬∃ G ∈ M, Inj k X G := by
    intro he
    rcases (ok.subset_iff_eq_or_mem od).mp sub with hkd | hkd
    · exact big (hkd ▸ he)
    · exact mem_irrefl k ((spec k).mpr ⟨hkd, he⟩)
  obtain ⟨G, hg, g⟩ := InternalCardinal.converse B hd hy hf f onto
  exact ⟨k, ⟨hk, ok, no, small⟩, Y, hy, power, G, hg, InternalCardinal.restrict sub g⟩

end IU1081
