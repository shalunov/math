module
public import Tiles9
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo
open Local
variable {n p w r : ℕ} {A : Set (Set (Space n))}

def inBox (x : Space n) := ∀ j, |x j| ≤ 1
def normalized (h : ℝ) (X : Set (Space n)) :=
  {z | inBox z ∧ (h = 0 → z = 0) ∧ (h ≠ 0 → (fun j => z j * h) ∈ X)}

def dilates (A : Set (Set (Space n))) :=
  {Y | ∃ X ∈ A, ∃ h, Y = normalized h X}

theorem dilates_family (hA : Family true A) : Family true (dilates A) := by
  obtain ⟨I,iI,F,hF,h⟩ := hA
  let J := Option I
  let U := joint (parameters J) (vars n)
  let G := fun t : J → ℝ => normalized (t none) (F (t ∘ some))
  have ht (i) : Term U (fun a => a.1 i) := .var (Or.inl ⟨_,⟨i,rfl⟩,rfl⟩)
  have hx : Tuple U Prod.snd := fun j => .var (Or.inr ⟨_,⟨j,rfl⟩,rfl⟩)
  have hb : Pred U (fun z => inBox z.2) := by
    apply Form.all
    intro j
    apply (((lt (hx j) (lit (-1))).neg).conj ((lt (lit 1) (hx j)).neg)).congr
    exact fun _ => by simp [abs_le]
  have hy : Tuple U (fun a => fun j => a.2 j * a.1 none) := by
    intro j
    simpa only [Term,Complex.ofReal_mul] using (hx j).mul (ht none)
  have hz := Local.eq (ht none) (lit 0)
  refine ⟨J,inferInstance,G,hb.conj ((impl hz (same hx (fixed (x := 0)))).conj
    (impl hz.neg (applyPf (F := F) (s := fun a => a.1 ∘ some) hF (fun i => ht (some i)) hy))),?_⟩
  rintro _ ⟨X,hx,h',rfl⟩
  obtain ⟨t,rfl⟩ := h X hx
  exact ⟨fun i => Option.elim i h' t,rfl⟩

theorem dim_normalized {X : Set (Space n)} (hd : DimLE p X) (h : ℝ) :
    DimLE p (normalized h X) := by
  intro s
  let V := base s '' normalized h X
  by_cases h0 : h = 0
  · have hs : V ⊆ {0} := by
      rintro _ ⟨x,hx,rfl⟩
      rw [hx.2.1 h0]
      rfl
    exact eq_empty_of_subset_empty ((interior_mono hs).trans (interior_singleton _).le)
  let f := fun z : Space (p+1) => h • z
  have hs : f '' interior V ⊆ base s '' X := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := interior_subset hz
    refine ⟨_,hx.2.2 h0,?_⟩
    funext i
    exact mul_comm _ _
  have ho : IsOpen (f '' interior V) := isOpenMap_smul₀ h0 _ isOpen_interior
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  exact (show f z ∈ (∅ : Set (Space (p+1))) from
    (hd s).le (interior_maximal hs ho (mem_image_of_mem f hz)))

theorem feature_box {x : Space n} {h : ℝ}
    (hb : ∀ i : Features n p (side p w), |powers h x i| ≤ 1) :
    inBox (fun j => x j / h) := by
  have hm : 1 < side p w := by
    have hp : 0 < mult p w ^ p := by unfold mult; positivity
    unfold side
    omega
  let a : Box p (side p w) := fun i => if i = 0 then ⟨1,hm⟩ else ⟨0,by omega⟩
  intro j
  have he := hb (fun _ => j,a)
  change |∏ i, (x j / h) ^ (a i).val| ≤ 1 at he
  rw [Finset.prod_eq_single 0] at he
  · simpa [a] using he
  · intro i _ hi
    simp [a,hi]
  simp

/-- Ordinary bounded-coordinate charts. Both the count and derivative
bound may depend on the family. Neither may depend on its member. -/
def UnitCharts (n p r : ℕ) :=
  ∀ A : Set (Set (Space n)), Family true A → (∀ X ∈ A, DimLE p X) →
    (∀ X ∈ A, ∀ x ∈ X, inBox x) →
    ∃ K B : ℕ, ∀ X ∈ A, ∃ g : Fin K → Space p → Space n,
      (∀ i j, JetBound r B (fun u => g i u j)) ∧
      ∀ x ∈ X, ∃ i u, cube u ∧ g i u = x

theorem scale_charts (h : UnitCharts n p (order p w)) : Parametrizes n w p := by
  classical
  intro A hA hd
  have hd' : ∀ X ∈ dilates A, DimLE p X := by
    rintro _ ⟨X,hx,t,rfl⟩
    exact dim_normalized (hd _ hx) t
  have hb' : ∀ X ∈ dilates A, ∀ x ∈ X, inBox x := by
    rintro _ ⟨X,_,t,rfl⟩ _ hx
    exact hx.1
  obtain ⟨K,B,hK⟩ := h _ (dilates_family hA) hd' hb'
  obtain ⟨C,hC⟩ := features_jet n p (side p w) (order p w) B
  let J := Fin K × Grid p C
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J,fun X hx H => ?_⟩
  obtain ⟨g,hg,hh⟩ := hK (normalized H X) ⟨X,hx,H,rfl⟩
  let v := fun i u (j : Features n p (side p w)) => monomial j.1 (g i u) j.2
  let f := fun a : J => v a.1 ∘ tile a.2
  refine ⟨fun l => f (e.symm l),fun l => small_chart (hC _ (hg (e.symm l).1)) _,?_⟩
  intro x hX hb
  have hy : (fun j => x j / H) ∈ normalized H X := by
    refine ⟨feature_box hb,?_,?_⟩
    · intro h0; ext; simp [h0]
    intro h0; simpa [h0] using hX
  obtain ⟨i,u,hu,he⟩ := hh _ hy
  obtain ⟨a,y,hy',eq⟩ := tiles_cover C hu
  refine ⟨e (i,a),y,hy',?_⟩
  change f (e.symm (e (i,a))) y = _
  rw [e.symm_apply_apply]
  funext j
  change monomial j.1 (g i (tile a y)) j.2 = _
  rw [eq,he]
  rfl
end EAC.ResultI.Count.HP.Geo
end
