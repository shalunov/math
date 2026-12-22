module
public import StrictDVRGrowth16
public import StrictRawRankTransfer16
@[expose] public section
noncomputable section
open Set Matrix Cardinal AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m r:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

open IsLocalRing Pivot15.Gauss Algebra
variable {D:Type} [CommRing D] [IsDomain D] [Algebra ℂ D] [IsDiscreteValuationRing D]
def dilation (w:ℕ)(c:D):(cut D).ResidueField:=coeffMap D (residue D c)*fibreVar D^w
theorem dilation_nz {w:ℕ}{c:D}(nz:residue D c≠0):dilation w c≠0:=by
  have v:fibreVar D≠0:=by rw [←fibre_var];exact fun h=>Polynomial.X_ne_zero ((fibre_inj D) (h.trans (map_zero _).symm))
  exact mul_ne_zero ((map_ne_zero (coeffMap D)).mpr nz) (pow_ne_zero w v)
theorem scaled_row_f (U:Rows n n)(f:Fin n→D)(b:ℕ)(π:D)(x:Fin n→Fr D)
    (read:∀i,algebraMap D (Fr D) (f i)=(algebraMap D _ π)^b*x i)(i):
    algebraMap D (Fr D) (linearRows U f i)=(algebraMap D _ π)^b*linearRows U x i:=by
  change (algebraMap D _) (∑j,(U i j:D)*f j)=_*∑j,(U i j:Fr D)*x j
  rw [map_sum,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _
  rw [map_mul,map_intCast,read];ring
theorem dilation_row (U:Rows n n)(b:ℕ)(f:Fin n→D)(i:Fin n):
    linearRows U (dilation b ∘ f) i=dilation b (linearRows U f i):=by
  change (∑j,(U i j:(cut D).ResidueField)*(coeffMap D (residue D (f j))*fibreVar D^b))=coeffMap D (residue D (∑j,(U i j:D)*f j))*_
  simp only [map_sum,map_mul,map_intCast,Finset.sum_mul,mul_assoc]
theorem assign_scales (B:Rows m n)(U H:Rows n n)(inv:H*U=1)(S:Set (Fin n))(e:Fin m↪Fin n)(g:Fin r↪Fin n)
    (back:selectRows e*U=B)(es:range e⊆S)(gc:range g=Sᶜ)
    (x:Fin n→Fr D)(π:D)(irr:Irreducible π)(a b:ℕ)(gap:a<b)
    (bounded:∀v,(∃z:D,algebraMap D _ z=(algebraMap D _ π)^a*intRow x (v ᵥ* U)) ↔ Supported S v)
    (f:Fin n→D)(readF:∀i,algebraMap D (Fr D) (f i)=(algebraMap D _ π)^b*x i)(fnz:∃j,residue D (f j)≠0)
    (d:Fin m→D)(readB:∀i,algebraMap D (Fr D) (d i)=(algebraMap D _ π)^a*intRow x (B i))(dnz:∃i,residue D (d i)≠0)
    (rank:(2:Cardinal)≤trdeg ℂ (adjoin ℂ (range (dilation a ∘ d)∪range (dilation b ∘ f)))):
    let w:=fun i=>if i∈S then a else b
    ∃c:Fin n→D,(∀i,algebraMap D (Fr D) (c i)=(algebraMap D _ π)^(w i)*linearRows U x i) ∧
      (∃i,residue D (c (e i))≠0) ∧ (∃i,residue D (c (g i))≠0) ∧
      let z:=fun i=>dilation (w i) (c i)
      (2:Cardinal)≤trdeg ℂ (adjoin ℂ (range (z∘e)∪range (z∘g))):=by
  let w:=fun i=>if i∈S then a else b
  have own (i) (hi:i∈S):∃u:D,algebraMap D _ u=(algebraMap D _ π)^a*linearRows U x i:=by
    have sev:Supported S (standardUnit i):=by intro j hj;simp [standardUnit,Pi.single_apply,show j≠i from fun he=>hj (he ▸ hi),eq_comm]
    have z:=(bounded _).mpr sev
    rw [show standardUnit i ᵥ* U=U i from Matrix.single_one_vecMul i U] at z
    rw [intRow_eq] at z;exact z
  let c (i:Fin n):D:=if hi:i∈S then (own i hi).choose else linearRows U f i
  let z:=fun i=>dilation (w i) (c i)
  have read (i):algebraMap D (Fr D) (c i)=(algebraMap D _ π)^(w i)*linearRows U x i:=by
    by_cases h:i∈S
    · simpa [c,w,h] using (own i h).choose_spec
    · simpa [c,w,h] using scaled_row_f U f b π x readF i
  have dE (i):c (e i)=d i:=by
    apply IsFractionRing.injective D (Fr D)
    rw [read,readB];have h:=es (show e i∈range e from ⟨i,rfl⟩)
    simp only [w,if_pos h]
    have bE:U (e i)=B i:=(select_mul e U i).symm.trans (congrFun back i)
    change _*(∑j,(U (e i) j:Fr D)*x j)=_*_
    rw [bE,intRow_eq]
  have va (i)(hi:i∈S):linearRows U (dilation b ∘ f) i=0:=by
    rw [dilation_row,dilation]
    have th:residue D (linearRows U f i)=0:=high_vanish π irr a b gap _ _ (c i) (scaled_row_f U f b π x readF i) (by simpa [w,hi] using read i)
    rw [th,map_zero,zero_mul]
  have non (i)(hi:i∉S):linearRows U (dilation b ∘ f) i=z i:=by simp [dilation_row,z,w,c,hi]
  have cb:z∘e=dilation a ∘ d:=by funext i;simp [Function.comp_def,z,w,dE,es (show e i∈range e from ⟨i,rfl⟩)]
  obtain ⟨j,hj⟩:=fnz
  obtain ⟨⟨i,zi⟩,higher⟩:=raw_rank_transfer U H inv S e g gc _ z _ cb va non ⟨j,dilation_nz hj⟩ rank
  obtain ⟨t,tn⟩:=dnz
  exact ⟨c,read,⟨t,by simpa [dE] using tn⟩,⟨i,fun h=>zi (by simp [z,dilation,h])⟩,higher⟩
end EAC.ResultI.Weighted15.Block16
end
