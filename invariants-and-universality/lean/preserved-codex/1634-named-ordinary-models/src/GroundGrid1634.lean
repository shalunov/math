import GroundSelect1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l)

def grid := prod omega.{u} omega
def cell (i j : ℕ) := pair (number.{u} i) (number j)

theorem cell_in (i j : ℕ) : cell.{u} i j ∈ grid :=
  pair_mem_prod.mpr ⟨number_mem _,number_mem _⟩

theorem grid_has {x} (h : x ∈ grid.{u}) : ∃ i j, x = cell i j := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp h
  obtain ⟨i,rfl⟩ := numbered ha
  obtain ⟨j,rfl⟩ := numbered hb
  exact ⟨i,j,rfl⟩

def advance (M S p y : ZFSet.{u}) :=
  ∃ n ∈ M, ∃ x ∈ M, p = pair n x ∧ ∃ i ∈ M, ∃ j ∈ M, x = pair i j ∧
    ∃ k ∈ M, pair j k ∈ S ∧
      ((i = ∅ ∧ y = pair k ∅) ∨ (∃ h ∈ M, pair h i ∈ S ∧ y = pair h k))

def nextCell (i j : ℕ) : ZFSet.{u} :=
  match i with
  | 0 => cell (j+1) 0
  | k+1 => cell k (j+1)

include B in
theorem advance_iff {S : ZFSet.{u}} (e : succCode S) (n : ZFSet.{u}) (hn : n ∈ omega)
    (i j : ℕ) (y) :
    advance M S (pair n (cell i j)) y ↔ y = nextCell i j := by
  have m (a) := B.transitive B.nat (number_mem a)
  constructor
  · rintro ⟨_,_,_,_,h,_,_,_,_,t,_,_,v,u⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp h
    obtain ⟨rfl,rfl⟩ := pair_inj.mp t
    have q := ((e _ _).mp v).2
    rw [← next_number] at q
    subst_vars
    rcases u with ⟨a,b⟩|⟨r,_,a,b⟩
    · have z := number_injective (show number.{u} i = number 0 from a)
      subst i
      exact b
    cases i with
    | zero =>
      have m := ((e _ _).mp a).2
      exact (notMem_empty r ((show (∅ : ZFSet.{u}) = insert r r from m).symm ▸ mem_insert r r)).elim
    | succ i =>
      have h := previous e a
      subst r
      exact b
  intro h
  refine ⟨_,B.transitive B.nat hn,_,B.space.pairing (m i) (m j),rfl,
    _,m i,_,m j,rfl,_,m (j+1),(e _ _).mpr ⟨number_mem j,next_number j⟩,?_⟩
  cases i with
  | zero => exact .inl ⟨rfl,h⟩
  | succ i => exact .inr ⟨_,m i,(e _ _).mpr ⟨number_mem i,next_number i⟩,h⟩

include B in
theorem Ground.grid_cover : ∃ F ∈ M, IsFunc omega grid F ∧
    ∀ x ∈ grid, ∃ i ∈ omega, pair i x ∈ F := by
  obtain ⟨S,hS,e⟩ := B.steps
  have hm := B.space.prod B.nat B.nat
  have z := B.transitive B.nat omega_zero
  let R := relation (prod omega grid) grid (advance M S)
  have hr : R ∈ M := B.rel (B.space.prod B.nat hm) hm (by unfold advance; internal_def)
  have rule (i j) : nextCell.{u} i j ∈ grid := by
    cases i <;> exact cell_in _ _
  have f : IsFunc (prod omega grid) grid R := by
    refine ⟨fun _ h => (mem_sep.mp h).1,?_⟩
    intro p hp
    obtain ⟨n,hn,x,hx,rfl⟩ := mem_prod.mp hp
    obtain ⟨i,j,rfl⟩ := grid_has hx
    exact ⟨nextCell i j,rel_mem.mpr ⟨hp,rule i j,(advance_iff B e n hn i j _).mpr rfl⟩,
      fun _ k => (advance_iff B e n hn i j _).mp (rel_mem.mp k).2.2⟩
  obtain ⟨F,hF,g,a,b⟩ := B.iterate hm hr (cell_in 0 0) f
  let hit := fun x => ∃ n ∈ omega, pair n x ∈ F
  have step (i j) (h : hit (cell i j)) : hit (nextCell i j) := by
    obtain ⟨n,hn,u⟩ := h
    obtain ⟨y,hy,_⟩ := g.2 _ (omega_succ hn)
    have h := (advance_iff B e _ hn i j y).mp (rel_mem.mp (b _ hn _ _ u hy)).2.2
    exact ⟨_,omega_succ hn,h ▸ hy⟩
  have diag (n : ℕ) : ∀ i j : ℕ, i+j = n → hit (cell i j) := by
    induction n with
    | zero =>
      intro i j k
      have : i = 0 := by omega
      have : j = 0 := by omega
      subst i; subst j
      exact ⟨_,omega_zero,a⟩
    | succ n ih =>
      intro i j
      induction j generalizing i with
      | zero =>
        intro h
        have : i = n+1 := by omega
        subst i
        exact step 0 n (ih 0 n (by omega))
      | succ j l =>
        intro h
        exact step (i+1) j (l (i+1) (by omega))
  refine ⟨F,hF,g,fun x hx => ?_⟩
  obtain ⟨i,j,rfl⟩ := grid_has hx
  exact diag _ i j rfl

include B in
theorem Ground.grid_small : Below M grid omega := by
  obtain ⟨F,hF,g,k⟩ := B.grid_cover
  exact B.reverse (B.space.prod B.nat B.nat) B.nat hF k (fun _ _ _ => func_single g)
    B.natInfinite.1.1 B.nat (B.below_sub B.nat B.nat (fun _ x => x))

end IU1634.Internal
