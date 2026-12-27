import IU1077SeedICC
import IU1077KazhdanObstruction
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Development Function Subgroup Set

abbrev Stage := Level Seed
def origin : Stage := ⟨⊥,inferInstance⟩
def metric (L : Stage) := seedWords.project L.π (QuotientGroup.mk'_surjective _)

theorem origin_inj : Injective origin.π := by
  intro x y e
  exact inv_mul_eq_one.mp (mem_bot.mp (QuotientGroup.eq.mp e))

theorem origin_dist (x y : Seed) :
    (metric origin).d (origin.π x) (origin.π y) = seedWords.d x y := by
  have aux (n) : (metric origin).d (origin.π x) (origin.π y) ≤ n ↔ seedWords.d x y ≤ n := by
    rw [Alphabet.d_le,Alphabet.d_le,metric,Alphabet.project_ball,← map_inv,← map_mul]
    exact ⟨by rintro ⟨z,h,e⟩; exact origin_inj e ▸ h,fun h => mem_image_of_mem _ h⟩
  exact le_antisymm ((aux _).mpr le_rfl) ((aux _).mp le_rfl)

/-- A specific sufficient finite-subgroup invariant for the power and
forcing steps. Preservation under a nontrivial filling is an open task. -/
def PrimeFinite (L : Stage) :=
  ∀ K : Subgroup L.Q, Finite K → Nat.card K = 1 ∨ Nat.Prime (Nat.card K)

structure Eligible (L : Stage) : Prop where
  infinite : Infinite L.Q
  conjugates : icc L.Q
  hyperbolic : ∃ δ, (metric L).FourPoint δ
  finite_control : PrimeFinite L
  torsion : ∀ x : L.Q, x ≠ 1 → IsOfFinOrder x →
    Odd (orderOf x) ∧ ∀ y, Commute x y → IsOfFinOrder y

theorem initial : Eligible origin := by
  have onto : Surjective origin.π := QuotientGroup.mk'_surjective _
  have := Straight.infinite_seed
  refine ⟨Infinite.of_injective _ origin_inj,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,rfl⟩ := onto x
    have e : a ≠ 1 := fun h => hx (by rw [h,map_one])
    apply ((Radial.seed_icc a e).image origin_inj.injOn).mono
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨origin.π g,by simp [conjBy]⟩
  · obtain ⟨δ,h⟩ := Radial.seed_hyperbolic
    refine ⟨δ,fun x y z t => ?_⟩
    obtain ⟨u,rfl⟩ := onto x
    obtain ⟨v,rfl⟩ := onto y
    obtain ⟨w,rfl⟩ := onto z
    obtain ⟨r,rfl⟩ := onto t
    simp only [origin_dist]
    exact h u v w r
  swap
  · intro x hx hfin
    obtain ⟨g,rfl⟩ := onto x
    obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hf : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr
      ⟨n,hn,origin_inj (by rw [map_pow,e,map_one])⟩
    exact (hx (by rw [Straight.no_torsion g hf,map_one])).elim
  intro K hK
  left
  have he : K = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨g,rfl⟩ := onto x
    have hf : IsOfFinOrder g := by
      let v : K := ⟨_,hx⟩
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨_,(isOfFinOrder_of_finite v).orderOf_pos,?_⟩
      apply origin_inj
      rw [map_pow,map_one]
      exact congrArg (fun z : K => z.val) (pow_orderOf_eq_one v)
    rw [Straight.no_torsion g hf,map_one]
    exact one_mem _
  rw [he,card_bot]

theorem stage_property (L : Stage) : Kazhdan L.Q :=
  kazhdan_quotient L.π (QuotientGroup.mk'_surjective _) kernel_property

def elementary (L : Stage) (H : Subgroup Seed) :=
  ∃ g : H.map L.π, (zpowers g).FiniteIndex

def keeps (L M : Stage) (F : Set Seed) :=
  ∀ x ∈ F, ∀ y ∈ F, M.π x = M.π y → L.π x = L.π y

def power (L : Stage) (g w : Seed) (n : ℕ) := L.odd g w (2*n+1)
def force (L : Stage) (H : Subgroup Seed) (a : seedWords.S → H) :=
  L.add (L.forceWords seedWords H a)

inductive Reached : Stage → Prop
  | start : Reached origin
  | odd {L : Stage} {g w : Seed} {n : ℕ} : Reached L → ¬ IsOfFinOrder (L.π g) →
      (∃ k : ℕ, 0 < k ∧ (L.π g)^k ∈ zpowers (L.π w)) →
      Eligible (power L g w n) → Reached (power L g w n)
  | even {L : Stage} {H : Subgroup Seed} {a : seedWords.S → H} :
      Reached L → H.FG → ¬ elementary L H → Eligible (force L H a) → Reached (force L H a)

theorem Reached.ready {L} (h : Reached L) : Eligible L := by
  cases h with
  | start => exact initial
  | odd _ _ _ e | even _ _ _ e => exact e

end
end IU1077.Cap.Filling
