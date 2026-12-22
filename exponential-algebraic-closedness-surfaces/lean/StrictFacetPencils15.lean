module
public import StrictProjectionEscape15
@[expose] public section
noncomputable section
open Set Filter Topology Module
namespace EAC.ResultI.StrictCone
variable {d n k : ℕ}

def rowForm (a : Row n) : Vec n →ₗ[ℂ] ℂ := ∑ j, (a j : ℂ) • LinearMap.proj j
@[simp] theorem rowForm_apply (a : Row n) (x : Vec n) : rowForm a x = lin a x := by
  simp [rowForm,lin,LinearMap.sum_apply]

/-- An integral common conormal to adjacent facets after slicing over P.
The lifts may differ by an equation from P. -/
def RelativeConormal (P : Rows k n) (A B : Rows 2 n) : Prop :=
  ∃ a b : Row n, (∀ x ∈ (integralRows A).ker, lin a x = 0) ∧
    (∀ x ∈ (integralRows B).ker, lin b x = 0) ∧
    (∀ x ∈ (integralRows P).ker, lin a x = lin b x) ∧
    ∃ x ∈ (integralRows P).ker, lin a x ≠ 0

def restrictedNormals (H : Submodule ℂ (Vec n)) (A : Rows 2 n) :
    Submodule ℂ (Dual ℂ H) := ((integralRows A).comp H.subtype).dualMap.range

theorem small_normals (H : Submodule ℂ (Vec n)) (A : Rows 2 n)
    (bad : H.map (integralRows A) ≠ ⊤) : finrank ℂ (restrictedNormals H A) ≤ 1 := by
  have := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr bad)
  simp at this
  rw [restrictedNormals,LinearMap.finrank_range_dualMap_eq_finrank_range,LinearMap.range_comp,Submodule.range_subtype]
  omega

theorem normals_stick (H : Submodule ℂ (Vec n)) (P : Rows k n)
    (inside : H ≤ (integralRows P).ker)
    (full : ∀ a : Row n, (∀ x ∈ H, lin a x = 0) → ∀ z ∈ (integralRows P).ker, lin a z = 0)
    {A B : Rows 2 n} (ha : H.map (integralRows A) ≠ ⊤) (hb : H.map (integralRows B) ≠ ⊤)
    (edge : RelativeConormal P A B) : restrictedNormals H A = restrictedNormals H B := by
  obtain ⟨a,b,pa,pb,same,z,hz,nz⟩ := edge
  let φ := (rowForm a).comp H.subtype
  have ne : φ ≠ 0 := by
    intro eq
    exact nz (full a (fun x hx => by simpa [φ] using LinearMap.congr_fun eq ⟨x,hx⟩) z hz)
  have ea : φ ∈ restrictedNormals H A := by
    rw [restrictedNormals,LinearMap.range_dualMap_eq_dualAnnihilator_ker,
      Submodule.mem_dualAnnihilator]
    intro y hy
    exact (rowForm_apply a y).trans (pa y hy)
  have eb : φ ∈ restrictedNormals H B := by
    rw [restrictedNormals,LinearMap.range_dualMap_eq_dualAnnihilator_ker,
      Submodule.mem_dualAnnihilator]
    intro y hy
    exact (rowForm_apply a y).trans ((same y (inside y.2)).trans (pb y hy))
  have part (M : Submodule ℂ (Dual ℂ H)) (mem : φ ∈ M) (small : finrank ℂ M ≤ 1) : ℂ ∙ φ = M :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr mem)
      ((finrank_span_singleton (K:=ℂ) ne).symm ▸ small)
  exact (part _ ea (small_normals H A ha)).symm.trans (part _ eb (small_normals H B hb))

def ActiveOver (W : Set (Point n)) (P : Rows k n) (A : Rows 2 n) :=
  Indep A ∧ (RegularFlat W A).Nonempty ∧
    ∀ z : Vec n, ∃ v ∈ (integralRows A).ker, integralRows P v = integralRows P z

/-- The combinatorial property needed on the dominating regular flat
spans: adjacency means one shared nonzero integral conormal modulo P.
This says nothing about X or its allowable directions of projection. -/
def FacetChains (W : Set (Point n)) (P : Rows k n) :=
  let F := {A : Rows 2 n // ActiveOver W P A}
  ∀ A B : F, Relation.ReflTransGen (fun p q : F => RelativeConormal P p.val q.val) A B

theorem planes_escape_common_pencil {V W : Set (Point (d+2))} {R} {X : Set (Vec (d+2))}
    (fib : FiberModel V R W) (hx : InitialComponent V X) (H : Submodule ℂ (Vec (d+2)))
    (rank : 2 ≤ finrank ℂ H) (sub : H ≤ Submodule.span ℂ X) (P : Rows k (d+2))
    (inside : H ≤ (integralRows P).ker)
    (full : ∀ a : Row (d+2), (∀ x ∈ H, lin a x = 0) → ∀ z ∈ (integralRows P).ker, lin a z = 0)
    (dom : Dominant W (fun p => monMap P p.2)) (chain : FacetChains W P) : GoodDirection W X := by
  classical
  by_contra ng
  let F := {A : Rows 2 (d+2) // ActiveOver W P A}
  have bad (a : F) : H.map (integralRows a.val) ≠ ⊤ := by
    intro all
    apply ng
    refine ⟨a.val,a.2.1,projected_dominance hx.2.1 hx.2.2.2.2.2 ?_,a.2.2.1⟩
    exact top_unique (all ▸ (Submodule.map_mono sub : H.map (integralRows a.val) ≤ _))
  have equal (a b : F) : restrictedNormals H a.val = restrictedNormals H b.val := by
    induction chain a b with
    | refl => rfl
    | tail _ ed ih => exact ih.trans (normals_stick H P inside full (bad _) (bad _) ed)
  have escape (x : H) (nx : x ≠ 0) : ∃ a : F, integralRows a.val x.val ≠ 0 := by
    obtain ⟨A,ha,reg,n,c⟩ := regular_avoids_with_projection fib x.val (fun eq => nx (Subtype.ext eq)) P
      (inside x.2) dom
    exact ⟨⟨A,ha,reg,c⟩,n⟩
  have non : H ≠ ⊥ := by intro eq; rw [eq,finrank_bot] at rank; omega
  obtain ⟨y,hy,hny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot non
  obtain ⟨a,_⟩ := escape ⟨y,hy⟩ (fun eq => hny (congrArg Subtype.val eq))
  let g := (integralRows a.val).comp H.subtype
  have sm := small_normals H a.val (bad a)
  have sk : finrank ℂ g.range ≤ 1 := by rwa [restrictedNormals,LinearMap.finrank_range_dualMap_eq_finrank_range] at sm
  have rk := g.finrank_range_add_finrank_ker
  have nk : g.ker ≠ ⊥ := by intro eq; rw [eq,finrank_bot,add_zero] at rk; omega
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nk
  obtain ⟨b,nb⟩ := escape x nx
  have eq := equal a b
  rw [restrictedNormals,restrictedNormals,LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker] at eq
  have same := Subspace.dualAnnihilator_inj.mp eq
  exact nb (show x ∈ ((integralRows b.val).comp H.subtype).ker from same ▸ hx)

/-- No rationality of the additive cone is required. Choose its
maximal block of integral annihilators; only connectivity of the
character-dominating regular flat spans over this block remains here. -/
theorem goodDirection_of_facet_chains {V W : Set (Point (d+2))} {R} {X : Set (Vec (d+2))}
    (fib : FiberModel V R W) (hx : InitialComponent V X) (ft : FiberTest W X)
    (chains : ∀ {k} (P : Rows k (d+2)), Indep P → Annihilates X P →
      Dominant W (fun p => monMap P p.2) → FacetChains W P) : GoodDirection W X := by
  let H := Submodule.span ℂ X
  obtain ⟨r,P,hi,inside,full⟩ := rational_envelope H
  have rank : 2 ≤ finrank ℂ H := finrank_span_lower hx.2.2.2.1
  have pr := Submodule.finrank_mono inside
  have dim := complex_ker_dim hi
  have lt : r < d+2 := by omega
  have ann : Annihilates X P := fun x hX => (integralRows_apply P x).symm.trans
    (inside (Submodule.subset_span hX))
  have dom := proper_annihilator_quotient fib ft P hi lt ann
  exact planes_escape_common_pencil fib hx H rank le_rfl P inside full dom (chains P hi ann dom)

end EAC.ResultI.StrictCone
end
