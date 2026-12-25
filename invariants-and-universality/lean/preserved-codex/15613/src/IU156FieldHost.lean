module
public import IU156FieldAdapters
public import IU156FieldSplit
public import IU156Tests
public import IU156Sharp

@[expose] public section
open scoped Cardinal Classical
open IU.Root.Packing
universe u
namespace IU.Root.Ch17.JointGroups.Boundary
noncomputable section

variable {K : Type u} [Field K] {c : Cardinal.{u}}
variable (E : Set (AdditiveWord K × AdditiveWord K)) (lie : Bool)

namespace FieldSplit

/-- The diagonal must also vanish in the Lie language. -/
def diag : Set K :=
  {b | (∃ p ∈ unaryTests E, p.2 = b) ∨ (lie = true ∧ b = 1)}

def pairs : Set (K × K) :=
  {p | p ∈ pairTests E ∨ (lie = true ∧ p = (1,1))}

theorem polar (b) (hb : b ∈ diag E lie) : (b,b) ∈ pairs E lie := by
  rcases hb with ⟨p,hp,rfl⟩ | ⟨h,rfl⟩
  · exact .inl (polarization_mem hp)
  · exact .inr ⟨h,rfl⟩

theorem tests {A : Type u} [AddCommGroup A] [Module K A]
    (hz : ∀ p ∈ unaryTests E, p.1 = 0) (G : A →ₗ[K] A →ₗ[K] A)
    (hl : ∀ x y z, G (G x y) z = 0) (hr : ∀ x y z, G x (G y z) = 0) :
    ((lie = true → ∀ x, G x x = 0) ∧
      AdditiveModels E (fun x y => G x y) (fun k x => k • x)) ↔
      (∀ p ∈ pairs E lie, ∀ x y, p.1 • G x y + p.2 • G y x = 0) ∧
      (∀ b ∈ diag E lie, ∀ x, b • G x x = 0) := by
  rw [bilinear_tests E G hl hr]
  constructor
  · rintro ⟨ha,hu,hp⟩
    constructor
    · rintro p (h | ⟨h,rfl⟩) x y
      · exact hp p h x y
      · exact unary_polarization G (a := 0) (b := 1)
          (fun x => by rw [ha h,smul_zero,zero_smul]) x y
    · rintro b (⟨p,hp,rfl⟩ | ⟨h,rfl⟩) x
      · rw [← hu p hp,hz p hp,zero_smul]
      · rw [ha h,smul_zero]
  · rintro ⟨hp,hq⟩
    refine ⟨fun h x => ?_,fun p h x => ?_,fun p h => hp p (.inl h)⟩
    · simpa only [one_smul] using hq 1 (.inr ⟨h,rfl⟩) x
    · rw [hz p h,zero_smul,hq _ (.inl ⟨p,h,rfl⟩)]

theorem singleton_host (hc : ℵ₀ ≤ c) (p : K × K) (h : p ∈ unaryTests E) (hne : p.1 ≠ 0) :
    FieldHost c E lie := by
  let B := (⊥ : Submodule K K)
  refine ⟨B,inferInstance,inferInstance,0,?_,?_,?_,?_,?_,?_⟩
  · exact Cardinal.mk_le_aleph0.trans hc
  · exact fun _ _ _ => Subsingleton.elim _ _
  · exact fun _ _ _ => Subsingleton.elim _ _
  · exact fun _ _ => Subsingleton.elim _ _
  · exact fun _ _ _ => Subsingleton.elim _ _
  · intro A _ _ G _ hl hr _ hE
    have hA := unary_nonzero_trivial G hl hne (((bilinear_tests E G hl hr).mp hE).1 p h)
    exact ⟨0,fun x y _ => hA.elim x y,fun _ _ => Subsingleton.elim _ _⟩

end FieldSplit
open FieldSplit

/-- Theorem 15.6.1, pp. 297–298. One universal internal two-step bilinear
    algebra for the requested identities, with alternation in the Lie case. -/
theorem field_host (hc : ℵ₀ ≤ c) (hK : Cardinal.mk K ≤ c) (ha : HypothesisA c) :
    FieldHost c E lie := by
  by_cases hz : ∀ p ∈ unaryTests E, p.1 = 0
  · let D := Slot c →₀ K
    have hD : Cardinal.mk D ≤ c := by
      have : Infinite (Slot c) := Cardinal.infinite_iff.mpr (hc.trans_eq (Cardinal.mk_ord_toType _).symm)
      rw [show D = (Slot c →₀ K) from rfl,Cardinal.mk_finsupp_of_infinite,Cardinal.mk_ord_toType]
      exact max_le le_rfl hK
    obtain ⟨B,add,mod,F,hB,hp,hq,hrec⟩ :=
      field_table hc ha.2 hK hD (pairs E lie) (diag E lie) (polar E lie)
    let H := FieldSplit.product F
    have hl (x y z : B × D) : H (H x y) z = 0 := by simp [H,product_eq]
    have hr (x y z : B × D) : H x (H y z) = 0 := by simp [H,product_eq]
    have ht := (tests E lie hz H hl hr).mpr
      ⟨fun p h x y => by
        simpa only [H,product_eq,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero,Prod.mk_zero_zero]
          using congrArg (fun w : D => ((0 : B),w)) (hp p h x.1 y.1),
       fun b h x => by
        simpa only [H,product_eq,Prod.smul_mk,smul_zero,Prod.mk_zero_zero]
          using congrArg (fun w : D => ((0 : B),w)) (hq b h x.1)⟩
    refine ⟨B × D,inferInstance,inferInstance,H,slot_card_pair hc hB hD,hl,hr,ht.1,ht.2,?_⟩
    intro A _ _ G hA l r alt hE
    obtain ⟨hgp,hgq⟩ := (tests E lie hz G l r).mp ⟨alt,hE⟩
    exact FieldSplit.receive F (P := pairs E lie) (Q := diag E lie) hrec G hA l r hgp hgq
  · push Not at hz
    obtain ⟨p,h,hne⟩ := hz
    exact singleton_host E lie hc p h hne

#print axioms field_host
end
end IU.Root.Ch17.JointGroups.Boundary
