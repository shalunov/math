import IU1077ExactSeed
set_option autoImplicit false
namespace IU1077.Cap.Development
open Function Subgroup
noncomputable section

abbrev Slot := Fin 9
def refl (i : Slot) := refls.get i
def vec (i : Slot) := lines.get i
def A (i : Slot) := zpowers (a (refl i))
def B (i : Slot) := zpowers (b (vec i))
def C (i : Slot) : Bool → Subgroup E
  | false => A i
  | true => B i

theorem paired (i : Slot) : (vec i,refl i) ∈ lines.zip refls := by
  have hs : ∀ j : Slot, (vec j,refl j) ∈ lines.zip refls := by decide +kernel
  exact hs i

theorem natural {u g : E} {n : ℕ} (hn : 0 < n) (hu : u^n = 1) (h : g ∈ zpowers u) :
    ∃ j : ℕ, u^j = g :=
  ((isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,hu⟩).mem_powers_iff_mem_zpowers.mpr h)

theorem a_nonzero {i : Slot} {g : E} (hg : g ∈ A i) (hne : g ≠ 1) :
    g = a (refl i) := by
  obtain ⟨j,rfl⟩ := natural (by decide : 0 < 2) (a_sq _) hg
  rw [pow_eq_pow_mod j (a_sq _)] at hne ⊢
  rcases show j%2 = 0 ∨ j%2 = 1 by omega with h|h
  · exact (hne (by rw [h,pow_zero])).elim
  rw [h,pow_one]

def offset (i : Slot) : ZMod 73 := refl i
def dir (i : Slot) : H :=
  let p := vec i
  ⟨p.2.2,p.2.1,2*p.1-p.2.1*p.2.2⟩
def scale (p : H) (s : F) : H := ⟨s*p.u,s*p.v,s*p.c⟩

theorem b_dir (i : Slot) : η (b (vec i)) = dir i := b_coords _ _ _

theorem b_nonzero {i : Slot} {g : E} (hg : g ∈ B i) (hne : g ≠ 1) :
    ∃ s : F, s ≠ 0 ∧ η g = scale (dir i) s := by
  have he := line7 (vec i) (List.get_mem lines i)
  obtain ⟨j,rfl⟩ := natural (by decide : 0 < 7) he hg
  refine ⟨j,fun hj => hne (kill_pow he hj),?_⟩
  rw [map_pow,b_dir,powers]
  rfl

/-- A point-to-point reduced segment in a bipartite coset graph. A step
crosses from a point to a tagged left coset containing it, then to a
different point of that coset. Distinct successive tags prevent reversal
at the intermediate point. The product is the relative endpoint. -/
inductive Segment {I : Type} (P : I → Subgroup E) : I → ℕ → E → Prop
  | single {i g} : g ∈ P i → g ≠ 1 → Segment P i 1 g
  | cons {i j g h n} : g ∈ P i → g ≠ 1 → i ≠ j → Segment P j n h →
      Segment P i (n+1) (g*h)

def LinkBound {I : Type} (P : I → Subgroup E) (k : ℕ) :=
  ∀ {i n g}, Segment P i n g → n < k → g ≠ 1

theorem c_bound (i : Slot) : LinkBound (C i) 2 := by
  rintro _ _ _ h
  cases h with
  | single _ h => exact fun _ => h
  | cons _ _ _ ht => cases ht <;> omega

end
end IU1077.Cap.Development
