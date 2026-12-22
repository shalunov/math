module
public import StrictFacetPencils15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.StrictCone
variable {n:ℕ} {W V : Set (Point n)}

def conjugatePoint (σ:ℂ ≃+* ℂ) (p:Point n) : Point n := (σ∘p.1,σ∘p.2)

private theorem chi_conj (σ:ℂ≃+*ℂ) (a:Row n) (y:Vec n) :
    chi a (σ∘y) = σ (chi a y) := by
  simp [chi]

/-- Even wildly discontinuous coefficient-field automorphisms preserve the literal, trivial-valuation tropicalization. -/
theorem trop_conjugate (σ:ℂ≃+*ℂ) (W:Set (Point n)) : Trop (conjugatePoint σ '' W)=Trop W := by
  have forward (τ:ℂ≃+*ℂ) (Z:Set (Point n)) : Trop Z ⊆ Trop (conjugatePoint τ '' Z) := by
    intro w h m a ha c hc rel
    apply h m a ha (τ.symm∘c) (fun i=>by simpa using hc i)
    intro p hp
    apply τ.injective
    have r:=rel _ (mem_image_of_mem _ hp)
    simp only [map_sum,map_mul,Function.comp_apply,RingEquiv.apply_symm_apply,map_zero]
    simpa only [conjugatePoint,chi_conj] using r
  apply Subset.antisymm _ (forward _ _)
  have e : conjugatePoint σ.symm '' (conjugatePoint σ '' W)=W := by
    ext p
    constructor
    · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
      simpa [conjugatePoint,Function.comp_def] using hq
    · intro hp
      exact ⟨_,⟨p,hp,rfl⟩,by simp [conjugatePoint,Function.comp_def]⟩
  simpa only [e] using forward σ.symm (conjugatePoint σ '' W)

private theorem wt_add' (a b:Row n) (w:Fin n→ℝ) : wt (a+b) w=wt a w+wt b w := by
  simp [wt,add_mul,Finset.sum_add_distrib]

/-- A presentation with repeated exponents is allowed. If one term alone
has maximal weight and its coefficient is nonzero, its class survives after
collecting like powers, even when all the other coefficients cancel. -/
theorem trop_not_peak {J:Type} [Fintype J] {w:Fin n→ℝ} (h:w∈Trop W)
    (a:J→Row n) (c:J→ℂ) (rel:∀p∈W,∑i,c i*chi (a i) p.2=0) (b:J)
    (nb:c b≠0) (peak:∀ i, i≠b → wt (a i) w<wt (a b) w) : False := by
  classical
  let S:=Finset.univ.image a
  have memS i : a i∈S:=Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let coef (u:Row n):ℂ:=∑ i,if a i=u then c i else 0
  let T:=S.filter fun u=>coef u≠0
  have ab : coef (a b)=c b := by
    unfold coef
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ kn
      have neq:a k≠a b:=fun eq=>by simpa [eq] using peak k kn
      simp [neq]
    · simp
  have inT:a b∈T:=Finset.mem_filter.mpr ⟨memS b,ab ▸ nb⟩
  let e:Fin (Fintype.card ↥T) ≃ ↥T := (Fintype.equivFin ↥T).symm
  let A (i:Fin (Fintype.card ↥T)) :Row n := (e i).val
  have Ainj:Function.Injective A:=Subtype.val_injective.comp e.injective
  have relT (p:Point n) (hp:p∈W): ∑ i,coef (A i)*chi (A i) p.2=0 := by
    rw [show (∑i,coef (A i)*chi (A i) p.2)=∑u:↥T,coef u.val*chi u.val p.2 from
        e.sum_comp (fun u=>coef u.val*chi u.val p.2)]
    rw [Finset.sum_coe_sort T (fun u=>coef u*chi u p.2)]
    calc
      _ = ∑u ∈ S,coef u*chi u p.2 := by
        apply Finset.sum_subset (Finset.filter_subset ..)
        intro v hv hn
        have :coef v=0:=by simpa [T,hv] using hn
        simp [this]
      _ = ∑i,c i*chi (a i) p.2 := by
        simp only [coef,Finset.sum_mul,ite_mul,zero_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single (a i)]
        · simp
        · intro u _ ne; simp [Ne.symm ne]
        · simp [memS]
      _ = 0 := rel _ hp
  let i:=e.symm ⟨a b,inT⟩
  obtain ⟨j,ji,le⟩:=h _ A Ainj (fun i=>coef (A i)) (fun i=>(Finset.mem_filter.mp (e i).2).2) relT i
  have ai:A i=a b:=by simp [A,i]
  obtain ⟨k,_,hk⟩:=Finset.mem_image.mp (Finset.mem_filter.mp (e j).2).1
  have kn:k≠b:=by
    intro eq
    apply ji
    apply Ainj
    exact hk.symm.trans (eq ▸ ai.symm)
  exact (peak k kn).not_ge (ai ▸ (show wt (A i) w ≤ wt (a k) w from hk.symm ▸ le))

end EAC.ResultI.StrictCone
end
