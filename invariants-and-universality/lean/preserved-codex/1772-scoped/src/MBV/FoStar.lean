import MBV.FoFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 550000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical
variable {P : Type u} [Preorder P] {ρ : Cardinal.{u}}
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "I" => Index ρ

namespace Wood.Star
/-- The root is the empty option. Each old neighbor candidate has its own
copy in each arm, so even a shared old neighbor cannot create a cycle. -/
abbrev Point (ρ : Cardinal.{u}) := Index ρ ⊕ Option (Index ρ × DeltaCount.Stage ρ)

theorem size (hr : ρ.IsSingular) (i : I) : #(Point ρ) = ρ := by
  have hi : #I ≤ ρ := (mk_ord_toType _).trans_le hr.cof_ord_lt.le
  have hv : #V = ρ := mk_ord_toType _
  have hp : #(I × V) ≤ ρ := by
    simp only [mk_prod,Cardinal.lift_id,hv]
    exact (mul_le_mul' hi le_rfl).trans_eq ((mul_eq_max hr.aleph0_le hr.aleph0_le).trans (max_self _))
  apply le_antisymm
  · unfold Point
    simp only [mk_sum,Cardinal.lift_id,mk_option]
    exact Cardinal.add_le_of_le hr.aleph0_le hi
      (Cardinal.add_le_of_le hr.aleph0_le hp (one_le_aleph0.trans hr.aleph0_le))
  · let leaf (x : V) : Point ρ := .inr (some (i,x))
    have inj : Function.Injective leaf :=
      fun _ _ he => (Prod.mk.inj (Option.some.inj (Sum.inr.inj he))).2
    exact hv.symm.trans_le (mk_le_of_injective inj)

variable {b : DeltaCount.Stage ρ → Cardinal.{u}} {a : DegreeChoices P ρ}
    {Y : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ)}
    (R : StarRead b a Y) (e : Point ρ ≃ DeltaCount.Stage ρ)

def row (i : I) : Option (I × V) → B
  | none => ⊤
  | some (j,x) => if i = j then Y.bit (R.arm i) x else ⊥

def bit : Point ρ → Point ρ → B
  | .inl i, .inr z => row R i z
  | .inr z, .inl i => row R i z
  | _, _ => ⊥

def graph : BooleanSimpleGraph B V :=
  let X : BooleanSimpleGraph B (Point ρ) :=
    ⟨bit R,fun x y => by cases x <;> cases y <;> rfl,fun x => by cases x <;> rfl⟩
  X.relabel e.symm

theorem edge (x y : Point ρ) : (graph R e).bit (e x) (e y) = bit R x y := by
  change bit R (e.symm (e x)) (e.symm (e y)) = _
  rw [e.symm_apply_apply,e.symm_apply_apply]

def height : Point ρ → ℕ
  | .inr none => 0
  | .inl _ => 1
  | .inr (some _) => 2

def parent : Point ρ → Point ρ
  | .inr (some (i,_)) => .inl i
  | _ => .inr none

theorem back (x y : Point ρ) (h : height y ≤ height x) (on : bit R x y ≠ ⊥) :
    y = parent x := by
  rcases x with i|(_|⟨i,v⟩) <;> rcases y with j|(_|⟨j,w⟩) <;>
    simp [height,bit,row,parent] at h on ⊢
  exact on.1

/-- In a nonempty finite restriction, a point of greatest height has
at most one possible neighbor, on the entire Boolean context. -/
theorem acyclic : Wood.Acyclic (graph R e) ⊤ := by
  intro T hT
  let n (x : V) := height (e.symm x)
  have le (x : V) : n x ≤ 2 := by
    unfold n
    rcases e.symm x with _|(_|_) <;> simp [height]
  have best : ∃ x ∈ T, ∀ y ∈ T, n y ≤ n x := by
    by_cases h : ∃ x ∈ T, n x = 2
    · obtain ⟨x,hx,eq⟩ := h
      exact ⟨x,hx,fun y _ => (le y).trans_eq eq.symm⟩
    have one (y : V) (hy : y ∈ T) : n y ≤ 1 := by
      have h2 := le y
      have ne : n y ≠ 2 := fun he => h ⟨y,hy,he⟩
      omega
    by_cases h1 : ∃ x ∈ T, n x = 1
    · obtain ⟨x,hx,eq⟩ := h1
      exact ⟨x,hx,fun y hy => (one y hy).trans_eq eq.symm⟩
    obtain ⟨x,hx⟩ := hT
    refine ⟨x,hx,fun y hy => ?_⟩
    have hy1 := one y hy
    have ne : n y ≠ 1 := fun he => h1 ⟨y,hy,he⟩
    omega
  obtain ⟨x,hx,maximal⟩ := best
  have only (y : T) (hy : (graph R e).bit x y.val ≠ ⊥) :
      e.symm y.val = parent (e.symm x) :=
    back R _ _ (maximal _ y.property) hy
  apply le_iSup_of_le (⟨x,hx⟩ : T)
  refine le_iInf fun y => le_iInf fun z => le_iInf fun ne => ?_
  have empty : (graph R e).bit x y.val ⊓ (graph R e).bit x z.val = ⊥ := by
    by_cases hy : (graph R e).bit x y.val = ⊥
    · rw [hy,bot_inf_eq]
    by_cases hz : (graph R e).bit x z.val = ⊥
    · rw [hz,inf_bot_eq]
    exact (ne (Subtype.ext (e.symm.injective ((only y hy).trans (only z hz).symm)))).elim
  change ⊤ ≤ ((graph R e).bit x y.val ⊓ (graph R e).bit x z.val)ᶜ
  rw [empty,compl_bot]

theorem nonarm (z : Option (I × V)) :
    #{y | (graph R e).bit (e (.inr z)) y ≠ ⊥} ≤ ρ.ord.cof := by
  let arm (i : I) := e (.inl i)
  have sub : {y | (graph R e).bit (e (.inr z)) y ≠ ⊥} ⊆ range arm := by
    intro y hy
    obtain ⟨(i|t),rfl⟩ := e.surjective y
    · exact ⟨i,rfl⟩
    · exact (hy (edge R e _ _)).elim
  exact (mk_le_mk_of_subset sub).trans (mk_range_le.trans_eq (mk_ord_toType _))

def read (hi : ∀ k, ℵ₀ ≤ b k) : StarRead b a (graph R e) where
  root := e (.inr none)
  arm i := e (.inl i)
  edge i := edge R e _ _
  bound := nonarm R e none
  short i k := by
    let S := {v | a.pick i k ⊓ Y.bit (R.arm i) v ≠ ⊥}
    let copy (v : S) := e (.inr (some (i,v.val)))
    have sub : {y | a.pick i k ⊓ (graph R e).bit (e (.inl i)) y ≠ ⊥} ⊆
        {e (.inr none)} ∪ range copy := by
      intro y hy
      obtain ⟨p,rfl⟩ := e.surjective y
      change a.pick i k ⊓ (graph R e).bit (e (.inl i)) (e p) ≠ ⊥ at hy
      rw [edge] at hy
      rcases p with j|(_|⟨j,v⟩)
      · exact (hy (inf_bot_eq _)).elim
      · exact Or.inl rfl
      · rcases eq_or_ne i j with rfl|ne
        · exact Or.inr ⟨⟨v,by simpa [S,bit,row] using hy⟩,rfl⟩
        · exact (hy (by simp [bit,row,ne])).elim
    exact (mk_le_mk_of_subset sub).trans ((mk_union_le _ _).trans
      (Cardinal.add_le_of_le (hi k) ((mk_singleton _).trans_le (one_le_aleph0.trans (hi k)))
        (mk_range_le.trans (R.short i k))))
  leaves i k := by
    obtain ⟨f,hf,le⟩ := R.leaves i k
    refine ⟨fun t => e (.inr (some (i,f t))),?_,?_⟩
    · intro x y h
      exact hf (Prod.mk.inj (Option.some.inj (Sum.inr.inj (e.injective h)))).2
    · intro x
      rw [edge]
      simpa [bit,row] using le x

/-- The star centered at a chosen point, restricted to a color piece, has
a small ground support. Apply the ordinary support bound there and use
its local enumeration at the center. -/
theorem capped (hr : ρ.IsSingular) (l : Levels ρ)
    (hi : ∀ k, ℵ₀ ≤ b k) (lt : ∀ k, b k < ρ) : Capped l (graph R e) := by
  let X := graph R e
  have localSize (x : V) (p : P) : ∃ q ≤ p, #{y | condition q ⊓ X.bit x y ≠ ⊥} < ρ := by
    obtain ⟨(i|z),rfl⟩ := e.surjective x
    · obtain ⟨q,hq,k,hk⟩ := condition_choose (p := p) (D := a.pick i) (le_top.trans (a.all i).ge)
      refine ⟨q,hq,lt_of_le_of_lt ?_ (lt k)⟩
      apply le_trans _ ((read R e hi).short i k)
      apply mk_le_mk_of_subset
      intro y hy he
      exact hy (bot_unique ((inf_le_inf hk le_rfl).trans he.le))
    · refine ⟨p,le_rfl,lt_of_le_of_lt ?_ hr.cof_ord_lt⟩
      apply le_trans _ (nonarm R e z)
      apply mk_le_mk_of_subset
      intro y hy he
      exact hy (bot_unique (inf_le_right.trans he.le))
  apply (capped_iff l X).mpr
  intro x p
  obtain ⟨q,hq,small⟩ := localSize x p
  let S (u v : V) := if u = x ∨ v = x then condition q ⊓ X.bit u v else ⊥
  let H : BooleanSimpleGraph B V :=
    ⟨S,fun u v => by simp only [S,or_comm,X.symm u v],
      fun u => by simp [S,X.loopless]⟩
  have atX (y : V) : H.bit x y = condition q ⊓ X.bit x y := ite_eq_left (Or.inl rfl)
  have short (u : V) : #{v | H.bit u v ≠ ⊥} < ρ := by
    rcases eq_or_ne u x with rfl|ne
    · simp only [atX]
      exact small
    · apply lt_of_le_of_lt _ ((mk_singleton x).trans_lt (one_lt_aleph0.trans_le hr.aleph0_le))
      apply mk_le_mk_of_subset
      intro v hv
      by_contra e'
      exact hv (ite_eq_right (not_or.mpr ⟨ne,e'⟩))
  obtain ⟨r,hrq,t,ht,f,hs,cover⟩ := (capped_iff l H).mp (capped_of_small l short) x q
  refine ⟨r,hrq.trans hq,t,ht,f,hs,fun y => ?_⟩
  have cut := cover y
  rw [atX,← inf_assoc,inf_eq_left.mpr (condition_mono hrq)] at cut
  exact cut

#print axioms size
#print axioms edge
#print axioms back
#print axioms acyclic
#print axioms nonarm
#print axioms read
#print axioms capped
end Wood.Star

/-- Use the original chosen arm supports on private copies, with a single
unconditional edge from each arm to the root. -/
theorem forest_star {P : Type u} [Preorder P] {ρ : Cardinal.{u}} (hr : ρ.IsSingular)
    (l : Levels ρ) (b : DeltaCount.Stage ρ → Cardinal.{u}) (hi : ∀ k, ℵ₀ ≤ b k)
    (lt : ∀ k, b k < ρ) (a : DegreeChoices P ρ) :
    ∃ X : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ),
      Capped l X ∧ Wood.Acyclic X ⊤ ∧ Nonempty (StarRead b a X) := by
  obtain ⟨Y,_,⟨R⟩⟩ := fixed_star hr l b hi lt a
  obtain ⟨e⟩ := (Cardinal.eq (α := Wood.Star.Point ρ) (β := DeltaCount.Stage ρ)).mp
    ((Wood.Star.size hr (l.rank R.root)).trans (mk_ord_toType _).symm)
  exact ⟨Wood.Star.graph R e,Wood.Star.capped R e hr l hi lt,Wood.Star.acyclic R e,
    ⟨Wood.Star.read R e hi⟩⟩

#check forest_star
#print axioms forest_star
end MixedBV
end
