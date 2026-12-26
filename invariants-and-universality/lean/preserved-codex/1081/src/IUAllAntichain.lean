import IUAllInj

/-!
# Maximal antichains inside the ground model

Well-order the vertices. A partial greedy antichain records a collection
of selected vertices. Every earlier omitted vertex must be adjacent
to some still earlier selected vertex. Membership induction shows that
two partial antichains agree below any stage reached by both.

Bounded Separation on the internal power set collects all partial
antichains. Their union satisfies the same rule. If some vertex is
uncovered, the least such vertex can be added to the union, contradicting
its definition.
-/

set_option autoImplicit false
noncomputable section
namespace IU1081
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet IU1082 IU1082.Conventional

namespace Greedy

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:25 " ⟹ₘ " => implies

def Independent (C S : ZFSet.{0}) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, pair x y ∈ C → x = y

def Earlier (C F S x i : ZFSet.{0}) : Prop :=
  ∃ j ∈ i, ∃ y ∈ S, pair y j ∈ F ∧ pair x y ∈ C

def Good (D C K F S : ZFSet.{0}) : Prop :=
  S ⊆ D ∧ Independent C S ∧
  ∀ y ∈ S, ∀ j ∈ K, pair y j ∈ F →
    ∀ i ∈ j, ∀ x ∈ D, pair x i ∈ F → x ∉ S → Earlier C F S x i

def goodF (D C K F S : Tm) : Fm :=
  (Ab S fun x => x ∊ₘ D) ∧ₘ
  (Ab S fun x => Ab S fun y => pack x y ∊ₘ C ⟹ₘ x ≐ₘ y) ∧ₘ
  Ab S fun y => Ab K fun j => pack y j ∊ₘ F ⟹ₘ
    Ab j fun i => Ab D fun x => pack x i ∊ₘ F ⟹ₘ negation (x ∊ₘ S) ⟹ₘ
      Eb i fun l => Eb S fun z => pack z l ∊ₘ F ∧ₘ pack x z ∊ₘ C

def test : Formula :=
  let t := fun (i : ℕ) (n : ℕ) => Term.var (n + i)
  goodF (t 1) (t 2) (t 3) (t 4) (t 0) 0

variable {M D C K F A : ZFSet.{0}}

/-- If one partial solution has selected x, every other partial solution
that has selected a later vertex has also selected x. -/
theorem agree (ok : K.IsOrdinal) (i : ZFSet.{0}) :
    ∀ S T, Good D C K F S → Good D C K F T →
    ∀ x ∈ S, ∀ y ∈ T, ∀ j ∈ K, i ∈ j → pair x i ∈ F → pair y j ∈ F → x ∈ T := by
  induction i using ZFSet.mem_wf.induction with
  | h i ih =>
    intro S T s t x hx y hy j hj hij ex ey
    by_contra hn
    obtain ⟨l, hl, z, hz, ez, e⟩ := t.2.2 y hy j hj ey i hij x (s.1 hx) ex hn
    have hz' := ih l hl T S t s z hz x hx i (ok.mem_trans hij hj) hl ez ex
    exact hn ((s.2.1 x hx z hz' e).symm ▸ hz)

theorem merge (ok : K.IsOrdinal) (f : Inj D K F) {U : ZFSet.{0}}
    (h : ∀ S ∈ U, Good D C K F S) : Good D C K F (sUnion U) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨S, hs, hx'⟩ := mem_sUnion.mp hx
    exact (h S hs).1 hx'
  · intro x hx y hy e
    obtain ⟨S, hs, hx'⟩ := mem_sUnion.mp hx
    obtain ⟨T, ht, hy'⟩ := mem_sUnion.mp hy
    have s := h S hs
    have t := h T ht
    obtain ⟨i, hi, ex⟩ := f.1 _ (s.1 hx')
    obtain ⟨j, hj, ey⟩ := f.1 _ (t.1 hy')
    rcases (ok.mem hi).mem_trichotomous (ok.mem hj) with hij | rfl | hji
    · have hxT := agree ok i S T s t x hx' y hy' j hj hij ex ey
      exact t.2.1 x hxT y hy' e
    · exact f.2.2 i hi x (s.1 hx') y (t.1 hy') ex ey
    · have hyS := agree ok j T S t s y hy' x hx' i hi hji ey ex
      exact s.2.1 x hx' y hyS e
  · intro y hy j hj ey i hij x hx ex hn
    obtain ⟨S, hs, hy'⟩ := mem_sUnion.mp hy
    have nx : x ∉ S := fun hx' => hn (mem_sUnion.mpr ⟨S, hs, hx'⟩)
    obtain ⟨l, hl, z, hz, ez, e⟩ := (h S hs).2.2 y hy' j hj ey i hij x hx ex nx
    exact ⟨l, hl, z, mem_sUnion.mpr ⟨S, hs, hz⟩, ez, e⟩

theorem largest (B : BoundedOps M) (hd : D ∈ M) (hc : C ∈ M)
    (hk : K ∈ M) (hf : F ∈ M) (ok : K.IsOrdinal) (f : Inj D K F) :
    ∃ A ∈ M, Good D C K F A ∧ ∀ S ∈ M, Good D C K F S → S ⊆ A := by
  obtain ⟨Q, hq, power⟩ := B.power _ hd
  let U := ZFSet.sep (Good D C K F) Q
  have hu : U ∈ M := B.transfer test (by decide) [D, C, K, F]
    (by simp [hd, hc, hk, hf]) hq _ (fun _ _ => Iff.rfl)
  refine ⟨_, B.sUnion hu, merge ok f (U := U) (fun _ h => (mem_sep.mp h).2), ?_⟩
  intro S hs s x hx
  exact mem_sUnion.mpr ⟨S, mem_sep.mpr ⟨(power _ hs).mpr s.1, s⟩, hx⟩

theorem earlier_of_neighbor (ok : K.IsOrdinal) (f : Inj D K F)
    (a : Good D C K F A) {x i : ZFSet.{0}} (hx : x ∈ D) (hi : i ∈ K)
    (ex : pair x i ∈ F) (hn : x ∉ A) (neigh : ∃ y ∈ A, pair x y ∈ C) :
    Earlier C F A x i := by
  obtain ⟨y, hy, e⟩ := neigh
  obtain ⟨j, hj, ey⟩ := f.1 _ (a.1 hy)
  rcases (ok.mem hi).mem_trichotomous (ok.mem hj) with hij | rfl | hji
  · exact a.2.2 y hy j hj ey i hij x hx ex hn
  · exact (hn ((f.2.2 _ hi x hx y (a.1 hy) ex ey).symm ▸ hy)).elim
  · exact ⟨j, hji, y, hy, ey, e⟩

theorem extend (ok : K.IsOrdinal) (f : Inj D K F)
    (symm : ∀ x ∈ D, ∀ y ∈ D, pair x y ∈ C → pair y x ∈ C)
    (a : Good D C K F A) {x i : ZFSet.{0}} (hx : x ∈ D) (hi : i ∈ K)
    (ex : pair x i ∈ F) (hn : ¬∃ y ∈ A, pair x y ∈ C)
    (before : ∀ j ∈ i, ∀ z ∈ D, pair z j ∈ F → ∃ y ∈ A, pair z y ∈ C) :
    Good D C K F (insert x A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rcases mem_insert_iff.mp hy with rfl | h
    · exact hx
    · exact a.1 h
  · intro y hy z hz e
    rcases mem_insert_iff.mp hy with rfl | hy'
    · rcases mem_insert_iff.mp hz with rfl | hz'
      · rfl
      · exact (hn ⟨z, hz', e⟩).elim
    · rcases mem_insert_iff.mp hz with rfl | hz'
      · exact (hn ⟨y, hy', symm y (a.1 hy') _ hx e⟩).elim
      · exact a.2.1 y hy' z hz' e
  · intro y hy j hj ey l hl z hz ez nz
    have nz' : z ∉ A := fun h => nz (mem_insert_of_mem _ h)
    have e : Earlier C F A z l := by
      rcases mem_insert_iff.mp hy with rfl | hy'
      · obtain rfl := f.2.1 _ hx _ hi _ hj ex ey
        exact earlier_of_neighbor ok f a hz (ok.mem_trans hl hi) ez nz' (before l hl z hz ez)
      · exact a.2.2 y hy' j hj ey l hl z hz ez nz'
    obtain ⟨m, hm, u, hu, eu, hzu⟩ := e
    exact ⟨m, hm, u, mem_insert_of_mem _ hu, eu, hzu⟩

theorem cover (B : BoundedOps M) (hd : D ∈ M) (ok : K.IsOrdinal) (f : Inj D K F)
    (refl : ∀ x ∈ D, pair x x ∈ C)
    (symm : ∀ x ∈ D, ∀ y ∈ D, pair x y ∈ C → pair y x ∈ C)
    (ha : A ∈ M) (a : Good D C K F A) (largestA : ∀ S ∈ M, Good D C K F S → S ⊆ A) :
    ∀ x ∈ D, ∃ y ∈ A, pair x y ∈ C := by
  intro x hx
  by_contra hn
  let U : Set ZFSet.{0} := {i | i ∈ K ∧ ∃ z ∈ D, pair z i ∈ F ∧ ¬∃ y ∈ A, pair z y ∈ C}
  have hu : U.Nonempty := by
    obtain ⟨i, hi, ex⟩ := f.1 x hx
    exact ⟨i, hi, x, hx, ex, hn⟩
  obtain ⟨i, ⟨hi, z, hz, ez, h⟩, hmin⟩ := ZFSet.mem_wf.has_min U hu
  have hs : insert z A ∈ M := by
    rw [ZFSet.insert_eq]
    exact B.union (B.singleton (B.transitive.mem_trans hz hd)) ha
  have s := extend ok f symm a hz hi ez h (by
    intro j hj w hw ew
    by_contra hn'
    exact hmin j ⟨ok.mem_trans hj hi, w, hw, ew, hn'⟩ hj)
  exact h ⟨z, largestA _ hs s (mem_insert _ _), refl z hz⟩

end Greedy

theorem maximal_of_bounded {M D C : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)
    (B : BoundedOps M) (hw : wellOrderAxiom.Realize M []) (hd : D ∈ M) (hc : C ∈ M)
    (refl : ∀ x ∈ D, pair x x ∈ C)
    (symm : ∀ x ∈ D, ∀ y ∈ D, pair x y ∈ C → pair y x ∈ C) :
    ∃ A ∈ M, A ⊆ D ∧ (∀ x ∈ A, ∀ y ∈ A, pair x y ∈ C → x = y) ∧
      ∀ x ∈ D, ∃ y ∈ A, pair x y ∈ C := by
  obtain ⟨K, hk, ok, F, hf, f, _⟩ := wellOrder_of_realize P hM hw hd
  obtain ⟨A, ha, a, l⟩ := Greedy.largest B hd hc hk hf ok f
  exact ⟨A, ha, a.1, a.2.1, Greedy.cover B hd ok f refl symm ha a l⟩

end IU1081
