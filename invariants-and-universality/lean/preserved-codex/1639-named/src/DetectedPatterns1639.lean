import LocalQuotient1639

/-! The interval lower bound for ordinary cuts of arbitrary Boolean
hosts. Conjugation patterns are read in the quotient for the actual
embedding piece. The exceptional case uses the published cube transfer
on each identity's own inclusion piece. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
namespace IU1639.NamedGroup
universe u
variable {κ d : Cardinal.{u}} {B S X Y Z : Type u} [CompleteBooleanAlgebra B]
    [Group S] [Group Y] [Group Z] {p : B} {V : ℕ → B} {D : EqValue B S}
    {I : Type u} {T : I → Type u} [∀ i, Group (T i)]

open Conjugation

theorem transport_pattern [LinearOrder X] (m : S →* Y) (n : S →* Z)
    (he : ∀ a b, m a = m b ↔ n a = n b) {f : X → X → Bool} (a : X → Fin 5 → S)
    (h : IntervalRealizes phi psi f (fun i => n ∘ a i)) :
    IntervalRealizes phi psi f (fun i => m ∘ a i) := by
  have hp (b : Bool) (x y : Fin 5 → S) : phi b (m ∘ x) (m ∘ y) ↔ phi b (n ∘ x) (n ∘ y) := by
    cases b <;> simp only [phi,Function.comp_apply,← map_inv,← map_mul,he]
  have hq (x y z : Fin 5 → S) : psi (m ∘ x) (m ∘ y) (m ∘ z) ↔ psi (n ∘ x) (n ∘ y) (n ∘ z) := by
    simp only [psi,Function.comp_apply,← map_inv,← map_mul,ne_eq,he]
  exact ⟨fun _ _ hij => (hp _ _ _).mpr (h.1 hij),
    fun _ _ _ hij hjk hz => (hq _ _ _).mpr (h.2 hij hjk hz)⟩

theorem power_pattern (hk : ℵ₀ ≤ κ) (hT : Detects p κ V T) (hm : SectionModels p V D)
    (x y : S) (hn : p ⊓ D.eq ⁅⁅x,y⁆,y⁆ 1 = ⊥)
    (f : IntervalOrdinal κ → IntervalOrdinal κ → Bool) :
    ∃ i, ∃ a : IntervalOrdinal κ → Fin 5 → T i, IntervalRealizes phi psi f a := by
  let t := tuple f x y
  let G := Subgroup.closure (tupleEntries t)
  have ht (i j) : t i j ∈ G := Subgroup.subset_closure ⟨(i,j),rfl⟩
  let a : IntervalOrdinal κ → Fin 5 → G := fun i j => ⟨t i j,ht i j⟩
  have hG := subgroup_closure_card_le hk (tupleEntries_card hk t)
  obtain ⟨i,s,hs,hsp,m,hme⟩ := hT G hG _ (power_models hm G)
  let c := con s D
  let n : G →* (Run f → c.Quotient) :=
    MonoidHom.mk' (fun g r => c.mk' (g.val r)) (fun g h => funext fun r => map_mul c.mk' _ _)
  have he (g h : G) : m g = m h ↔ n g = n h := by
    rw [hme,funext_iff]
    exact le_iInf_iff.trans (forall_congr' fun r => (project_eq s D (g.val r) (h.val r)).symm)
  have hxy : ⁅⁅c.mk' x,c.mk' y⁆,c.mk' y⁆ ≠ 1 :=
    fun h => separates hs hsp hn ((project_triple s D x y y).mp h)
  have heq : (fun i => n ∘ a i) = tuple f (c.mk' x) (c.mk' y) := by
    funext j k r
    change c.mk' (tuple f x y j k r) = _
    fin_cases k <;> simp [tuple,apply_ite] <;> split_ifs <;> simp_all
    exact map_inv c.mk' y
  refine ⟨i,_,transport_pattern m n he a ?_⟩
  rw [heq]
  exact Conjugation.realize f _ _ hxy

theorem detected_repeated (hr : κ.IsRegular) (hu : ℵ₀ < κ) (hd : ℵ₀ ≤ d)
    (hdκ : d < κ) (hl : κ < 2 ^ d) (L : IntervalLadderSystem κ d)
    (hs : ∀ i, #(T i) ≤ κ) (ht : Detects p κ V T) (hm : SectionModels p V D)
    (x y : S) (hn : p ⊓ D.eq ⁅⁅x,y⁆,y⁆ 1 = ⊥) : 2 ^ d ≤ #I :=
  lower_from_patterns hr hu hd hdκ hl L (fun i => Fin 5 → T i)
    (fun _ => phi) (fun _ => psi) (fun i => interval_finite_tuple_card hr.1 (hs i) 5)
    (fun i => exclusion (T i)) (power_pattern hr.1 ht hm x y hn)

theorem detected_exceptional (hr : κ.IsRegular) (hu : ℵ₀ < κ) (hd : ℵ₀ ≤ d)
    (hdκ : d < κ) (hl : κ < 2 ^ d) (L : IntervalLadderSystem κ d)
    (hs : ∀ i, #(T i) ≤ κ) (ht : Detects p κ V T) (hm : SectionModels p V D)
    (he : ∀ x y : S, p ≤ D.eq ⁅⁅x,y⁆,y⁆ 1) (x y z : S)
    (hn : p ⊓ D.eq ⁅⁅x,y⁆,z⁆ 1 = ⊥) : 2 ^ d ≤ #I := by
  apply lower_from_patterns hr hu hd hdκ hl L (fun i => Fin 13 → T i)
    (fun _ => Cube.Element.phi) (fun _ => Cube.Element.psi)
    (fun i => interval_finite_tuple_card hr.1 (hs i) 13)
    (fun i => Cube.Element.exclusion (T i))
  intro f
  have hlaw : GroupModels (active p V) (Cube.Element F3.{u} f) :=
    cube_laws hm he x y z hn Cube.Element.repeated_mathlib Cube.Element.power_three
  have hF : #F3.{u} ≤ κ := mk_le_aleph0.trans hr.1
  obtain ⟨i,m,hi⟩ := active_cover ht _ (Cube.Element.group_card hr.1 hF f).le hlaw
  exact ⟨i,_,intervalRealizes_map (fun x => m ∘ x)
    (Cube.Element.phi_map m) (Cube.Element.psi_map m hi) (Cube.Element.realize f F3.{u})⟩

end IU1639.NamedGroup
