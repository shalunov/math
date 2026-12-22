module
public import OrdinaryWallCode16
public import WeightedExceptionalDirections15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.Ordinary16
open Weighted15
variable {n:ℕ} {X:Set (Vec n)} {W:Set (Point n)} {A:Rows 2 n}
def divisor (s:Option ℝ):Vec 2→ₗ[ℂ]ℂ:=
  match s with
  | none=>LinearMap.proj 0
  | some t=>LinearMap.proj 1 - (t:ℂ) • LinearMap.proj 0

theorem nondiv (s:Option ℝ):∃y:Vec 2,divisor s y≠0:=by
  cases s with
  | none=>exact ⟨![1,0],one_ne_zero⟩
  | some t=>exact ⟨![0,1],by simp [divisor]⟩

theorem divisor_orbits (hx:ClosedPrime X) (dim:¬AtLeast X id 3)
    (conic:∀x∈X,∀c:ℂ,c≠0→c • x∈X) (dom:Dominant X (addMap A)) (s:Option ℝ):
    ∃T:Set (Vec n),T.Finite ∧ ∀x∈X,divisor s (addMap A x)=0→x≠0→∃z∈T,∃c:ℂ,c≠0 ∧ x=c • z:=by
  let F:Vec n→ₗ[ℂ]ℂ:=(divisor s).comp (integralRows A)
  let S:Set (Vec n):={x|x∈X ∧ F x=0}
  obtain ⟨P,eq⟩:=as_polynomial (poly_linear F)
  have nn:∃z∈X,F z≠0:=by
    by_contra! h
    obtain ⟨y,ne⟩:=nondiv s
    exact ne (dom _ (poly_linear (divisor s)) (fun x hx=>by rw [←integralRows_apply];exact h x hx) y)
  let w:Fin n→ℕ:=fun _=>1
  have ws (t:ℂ) (z:Vec n):weightScale w t z=t • z:=by ext j;simp [weightScale,w]
  obtain ⟨T,ft,_,orbits⟩:=finite_weighted_exception hx dim (show S⊆X from fun _ h=>h.1) P
    (fun z hz=>(eq z).symm.trans hz.2) (by simpa only [←eq] using nn) w (fun _=>Nat.zero_lt_one)
    (fun z hz t tn=>by rw [ws];exact ⟨conic z hz.1 t tn,by rw [map_smul,hz.2,smul_zero]⟩)
  refine ⟨T,ft,fun x hx van nz=>?_⟩
  obtain ⟨z,h,c,nc,e⟩:=orbits x ⟨hx,by change divisor s (integralRows A x)=0;rw [integralRows_apply];exact van⟩ nz
  exact ⟨z,h,c,nc,e.trans (ws ..)⟩

/-- All actual wall hits over one dominant flat are contained in a fixed
finite union of true complex dilation orbits, unless OrdinaryContact is
already achieved. Both signs of the real normalization are retained. -/
theorem wall_orbits (hx:ClosedPrime X) (dim:¬AtLeast X id 3)
    (conic:∀x∈X,∀c:ℂ,c≠0→c • x∈X) (wc:ClosedG W) (wi:Irred W)
    (no:¬OrdinarySheet W X) (A:Rows 2 n) (hi:Indep A) (dom:Dominant X (addMap A)):
    ∃T:Set (Vec n),T.Finite ∧ ∀x∈X,x≠0→ ∀v,addMap A x=imaginaryBase v→ realVector x∈closure (RegularFlat W A)→
      ∃z∈T,∃c:ℂ,c≠0 ∧ x=c • z:=by
  classical
  let C:=physicalContact W X A
  let L:=fun a:ℝ=>{t:ℝ|![a,t]∈C}
  let K:Set (Option ℝ):={none} ∪ Option.some '' L 1 ∪ (fun t:ℝ=>some (-t)) '' L (-1)
  have fs (a:ℝ) (na:a≠0):(L a).Finite:=finite_wall_slopes hx dim conic wc wi no A hi dom _ na
  have fk:K.Finite:=((finite_singleton _).union ((fs 1 one_ne_zero).image _)).union ((fs (-1) (by norm_num)).image _)
  choose T ft good using divisor_orbits hx dim conic dom
  refine ⟨⋃s∈K,T s,fk.biUnion (fun s _=>ft s),fun x hx nx v hv hr=>?_⟩
  have mem:v∈C:=⟨x,hx,hv,hr⟩
  have slice (a c:ℝ) (cp:0<c) (e:c*v 0=a):c*v 1∈L a:=by
    have vec:c • v=![a,c*v 1]:=by funext i;fin_cases i;exact e;rfl
    change ![a,c*v 1]∈C;rw [←vec];exact physical_smul conic mem cp
  have existsCut: ∃s∈K,divisor s (imaginaryBase v)=0:=by
    rcases lt_trichotomy (v 0) 0 with neg|null|pos
    · let c:ℝ:= -(v 0)⁻¹
      have cp:0<c:=by change 0< -(v 0)⁻¹;exact neg_pos.mpr (inv_lt_zero.mpr neg)
      have eq:c*v 0= -1:=by dsimp only [c];field_simp [neg.ne]
      refine ⟨some (-(c*v 1)),Or.inr ⟨_,slice _ _ cp eq,rfl⟩,?_⟩
      have e:-(c*v 1)*v 0=v 1:=by linear_combination -(v 1)*eq
      simp [divisor,imaginaryBase,Complex.ext_iff,Complex.mul_re,Complex.mul_im,e] <;> linarith
    · exact ⟨none,Or.inl (Or.inl rfl),by simp [divisor,imaginaryBase,null]⟩
    · let c:ℝ:=(v 0)⁻¹
      have cp:0<c:=inv_pos.mpr pos
      have eq:c*v 0=1:=by dsimp only [c];field_simp [pos.ne']
      refine ⟨some (c*v 1),Or.inl (Or.inr ⟨_,slice _ _ cp eq,rfl⟩),?_⟩
      have e:(c*v 1)*v 0=v 1:=by linear_combination (v 1)*eq
      simp [divisor,imaginaryBase,Complex.ext_iff,Complex.mul_re,Complex.mul_im,e] <;> linarith
  obtain ⟨s,hs,vh⟩:=existsCut
  obtain ⟨z,hz,c,nc,e⟩:=good s x hx (hv ▸ vh) nx
  exact ⟨z,mem_iUnion₂.mpr ⟨s,hs,hz⟩,c,nc,e⟩
end EAC.ResultI.StrictCone.Ordinary16
end
