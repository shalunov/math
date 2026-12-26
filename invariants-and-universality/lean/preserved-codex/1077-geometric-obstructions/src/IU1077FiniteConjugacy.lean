import IU1077WordMetric
set_option autoImplicit false
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Subgroup Set Function
variable {G : Type} [Group G] (W : Alphabet G)

/-- Centers are computed in vertices of the Cayley graph. -/
def encloses (S : Set G) (p : G) (r : ℕ) := ∀ z ∈ S, W.d p z ≤ r

theorem center (S : Set G) (hf : S.Finite) :
    ∃ p r, W.encloses S p r ∧ ∀ q t, W.encloses S q t → r ≤ t := by
  have ht : ∃ r, ∃ p, W.encloses S p r := by
    obtain ⟨m,hm⟩ := (hf.image (W.d 1)).exists_le
    exact ⟨m,1,fun z hz => hm _ (mem_image_of_mem _ hz)⟩
  obtain ⟨p,hp⟩ := Nat.find_spec ht
  exact ⟨p,_,hp,fun q t hq => Nat.find_min' ht ⟨q,hq⟩⟩

theorem center_diameter {δ : ℕ} (hh : W.FourPoint δ)
    {S : Set G} {p q : G} {r : ℕ} (hp : W.encloses S p r)
    (hl : ∀ x t, W.encloses S x t → r ≤ t)
    (hq : W.encloses S q r) (hs : S.Nonempty) : W.d p q ≤ 4*δ+1 := by
  obtain ⟨m,hu,hv⟩ := W.midpoint p q
  have ha (z : G) (hz : z ∈ S) :
      W.d m z + W.d p q ≤ (W.d p q+1)/2 + r + 2*δ := by
    apply le_trans (hh m z p q)
    rw [W.d_symm z q,W.d_symm z p]
    exact Nat.add_le_add_right
      (max_le (Nat.add_le_add hu (hq z hz)) (Nat.add_le_add hv (hp z hz))) _
  obtain ⟨a,ha'⟩ := hs
  have hm := ha a ha'
  have h := hl m ((W.d p q+1)/2+r+2*δ-W.d p q) (fun z hz => by
    have := ha z hz
    omega)
  omega

/-- The same conjugator moves every element of the finite subgroup
into the radius 4δ+1 ball. The radius does not depend on its order. -/
theorem conjugate_finite {δ : ℕ} (hh : W.FourPoint δ) (K : Subgroup G) [Finite K] :
    ∃ p : G, ∀ g ∈ K, p⁻¹*g*p ∈ W.ball (4*δ+1) := by
  obtain ⟨p,r,hp,hl⟩ := W.center (K : Set G) (Set.toFinite _)
  refine ⟨p,fun g hg => ?_⟩
  rw [mul_assoc,← W.d_le]
  apply W.center_diameter hh hp hl _ ⟨1,K.one_mem⟩
  intro z hz
  have h := hp (g⁻¹*z) (K.mul_mem (K.inv_mem hg) hz)
  simpa using ((W.d_left g p (g⁻¹*z)).le.trans h)

theorem finite_bound {δ : ℕ} (hh : W.FourPoint δ) (K : Subgroup G) [Finite K] :
    Nat.card K ≤ Nat.card (W.ball (4*δ+1)) := by
  have : Finite (W.ball (4*δ+1)) := (W.ball_finite _).to_subtype
  obtain ⟨p,hp⟩ := W.conjugate_finite hh K
  let f : K → W.ball (4*δ+1) := fun g => ⟨_,hp g g.property⟩
  apply Nat.card_le_card_of_injective f
  intro g h he
  have hval : p⁻¹*g.val*p = p⁻¹*h.val*p := congrArg Subtype.val he
  exact Subtype.ext (mul_left_cancel (mul_right_cancel hval))

/-- Only finitely many subgroups can meet every finite conjugacy class
of subgroups as representatives in this ball. -/
theorem finite_catalog {δ : ℕ} (hh : W.FourPoint δ) :
    ∃ T : Set (Subgroup G), T.Finite ∧
      ∀ K : Subgroup G, Finite K → ∃ p : G, K.map (MulAut.conj p).toMonoidHom ∈ T := by
  let T := {K : Subgroup G | (K : Set G) ⊆ W.ball (4*δ+1)}
  have hinj : Injective (fun K : Subgroup G => (K : Set G)) := SetLike.coe_injective
  have hf : T.Finite := (W.ball_finite _).powerset.preimage hinj.injOn
  refine ⟨T,hf,?_⟩
  intro K hK
  obtain ⟨p,hp⟩ := W.conjugate_finite hh K
  refine ⟨p⁻¹,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  change p⁻¹*g*(p⁻¹)⁻¹ ∈ W.ball _
  rw [inv_inv]
  exact hp g hg

end
end IU1077.Alphabet
