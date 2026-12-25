import BAssemble
import BK
import BHFactor

namespace Blocks.System
universe u
open Cardinal
variable {k D B L I : Type u} [Field k] [AddCommGroup D] [Module k D]
  {lie : Bool} {T : Set (Term k × Term k)} {n : ℕ}
  {P : I → Sheet k D B L} (A : System P lie T n)

/-- The restrictions through two different presentations are evaluated
on their intersection. Only deletion in the quotient is used. -/
theorem cut_kernel (Φ : A.E.V →ₗ[k] D × D)
    (hΦ : ∀ i x, Φ (retain A.gen A.del (P i).region x) = (P i).data (A.p i x))
    (i : I) (x : A.E.V) (hx : A.p i x = 0) :
    retain A.gen A.del (P i).region x ∈ A.K := by
  intro j s
  have h :
      (P j).data (A.p j (retain A.gen A.del s (retain A.gen A.del (P i).region x))) =
      (P i).data (A.p i (retain A.gen A.del ((P j).region ∩ s) x)) := by
    rw [← hΦ, ← hΦ, retain_inter, retain_inter, retain_inter]
    rw [Set.inter_comm (P i).region,Set.inter_assoc]
  exact (congrArg Prod.snd h).trans (A.base_cut i _ x hx)

theorem simultaneous (Φ : A.E.V →ₗ[k] D × D)
    (hΦ : ∀ i x, Φ (retain A.gen A.del (P i).region x) = (P i).data (A.p i x))
    {H : Algebra k} (p : A.E.V →ₗ[k] H.V)
    (hom : ∀ x y, p (A.E.op x y) = H.op (p x) (p y))
    (ker : ∀ x, p x = 0 ↔ x ∈ A.K ∧ (Φ x).1 = 0) (i : I) :
    Embeds (P i).alg H := by
  let e := retain A.gen A.del (P i).region
  refine embeds_through (E := A.E) (A.p i) (p.comp e) (A.onto i) (A.mul i) ?_ ?_
  · intro x y
    simp only [LinearMap.comp_apply,e,retain_mul,hom]
  · intro x
    rw [LinearMap.comp_apply,ker]
    unfold e
    rw [hΦ]
    constructor
    · intro hx
      exact ⟨A.cut_kernel Φ hΦ i x hx, congrArg Subtype.val hx⟩
    · exact fun h => Subtype.ext h.2

theorem build (he : Exact lie T n) (hc : Coherent P n) (good : ∀ i, (P i).Good lie T n)
    {μ b : Cardinal.{u}} (hL : #L ≤ μ) (hb : ℵ₀ ≤ b) (hk : #k ≤ b) (hsize : #(B × L) ≤ b) :
    ∃ H : Algebra k, #H.V ≤ b ∧ Member lie T n μ H.op ∧ ∀ i, Embeds (P i).alg H := by
  obtain ⟨A⟩ := exists_system good
  obtain ⟨Φ,hΦ⟩ := A.assemble he hc
  let U := A.K ⊓ LinearMap.ker ((LinearMap.fst k D D).comp Φ)
  obtain ⟨H,p,hH,onto,mul,ker⟩ := double_quotient (E := A.E) A.model A.g A.gen A.del
    hL A.K U inf_le_left A.ann A.top A.invariant
  exact ⟨H,(mk_le_of_surjective onto).trans (gen_card A.gen hb hk hsize),hH,
    A.simultaneous Φ hΦ p mul ker⟩

end Blocks.System
