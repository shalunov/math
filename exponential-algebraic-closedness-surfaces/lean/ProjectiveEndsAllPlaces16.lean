module
public import ProjectiveEndsPlaces16
public import StrictNormalDense14
@[expose] public section
noncomputable section
open Polynomial Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Pivot15.Ends
open Normal14 StrictCone
variable {S:Type} [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra (BP 2) S]
  [IsScalarTower ℂ (BP 2) S] [FaithfulSMul (BP 2) S] [Algebra.IsIntegral (BP 2) S]
  [Module.Finite (BP 2) S] [Algebra.FiniteType ℂ S] {n:ℕ}
theorem exterior_open (r:ℝ):IsOpen {u|exterior r u}:=by
  exact (isOpen_lt continuous_const (continuous_apply (0:Fin 2)).norm).union
    (isOpen_lt continuous_const (continuous_apply (1:Fin 2)).norm)
/-- There is just one exterior label for EVERY closed point of a finite
affine integral surface over the two-coordinate normalization. Includes
branch points and singular fibres, without an assumed external covering. -/
theorem all_place_end (s:Fin n→S) (A B:Set (Vec n)) (oa:IsOpen A)(ob:IsOpen B)(dis:Disjoint A B)(r:ℝ)
    (cover:∀τ:S→ₐ[ℂ]ℂ,exterior r (baseValue (d:=2) τ)→τ∘s∈A∪B):
    (∀τ:S→ₐ[ℂ]ℂ,exterior r (baseValue (d:=2) τ)→τ∘s∈A) ∨
    (∀τ:S→ₐ[ℂ]ℂ,exterior r (baseValue (d:=2) τ)→τ∘s∈B):=by
  obtain ⟨D,dn,labels⟩:=generic_place_end s A B oa ob dis r cover
  have extend {M N:Set (Vec n)}(op:IsOpen N)(dj:Disjoint M N)
      (cov:∀τ:S→ₐ[ℂ]ℂ,exterior r (baseValue (d:=2) τ)→τ∘s∈M∪N)
      (all:∀τ:S→ₐ[ℂ]ℂ,exterior r (baseValue (d:=2) τ)→MvPolynomial.eval (baseValue (d:=2) τ) D≠0→τ∘s∈M):
      ∀τ:S→ₐ[ℂ]ℂ,exterior r (baseValue (d:=2) τ)→τ∘s∈M:=by
    intro τ far;rcases cov τ far with hit|bad;exact hit
    obtain ⟨ω,non,lim⟩:=affine_dense τ (algebraMap (BP 2) S D) (by simpa only [map_zero] using (FaithfulSMul.algebraMap_injective (BP 2) S).ne dn)
    let u:=Ultrafilter.of (atTop:Filter ℕ)
    have base:Tendsto (fun j=>baseValue (d:=2) (ω j)) (u:Filter ℕ) (𝓝 (baseValue (d:=2) τ)):=tendsto_pi_nhds.mpr fun i=>lim _
    have coords:Tendsto (fun j=>ω j∘s) (u:Filter ℕ) (𝓝 (τ∘s)):=tendsto_pi_nhds.mpr fun i=>lim _
    have f:=base.eventually ((exterior_open r).mem_nhds far)
    obtain ⟨i,hf,hn⟩:=(f.and (coords.eventually (op.mem_nhds bad))).exists
    have alive:MvPolynomial.eval (baseValue (d:=2) (ω i)) D≠0:=fun eq=>non i ((over_baseValue (d:=2) (ω i) D).trans eq)
    exact False.elim (Set.disjoint_left.mp dj (all (ω i) hf alive) hn)
  exact labels.imp (extend ob dis cover) (extend oa dis.symm (by simpa only [union_comm] using cover))
end EAC.ResultI.Pivot15.Ends
end
