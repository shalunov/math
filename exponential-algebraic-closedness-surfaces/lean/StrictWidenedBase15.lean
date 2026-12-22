module
public import StrictFiniteNormalization15
@[expose] public section
noncomputable section
open Set Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {R S A H:Type} [CommRing R] [CommRing S] [CommRing A] [CommRing H]
  [Algebra R S] [Algebra R A] [Algebra S H] [Algebra A H] [Algebra R H] [IsScalarTower R S H] [IsScalarTower R A H]
abbrev widened (A S H:Type) [CommRing A] [CommRing S] [CommRing H] [Algebra S H] [Algebra A H] :=
  adjoin A (range (algebraMap S H))
def widen : S→+*widened A S H := (algebraMap S H).codRestrict _ (fun x=>subset_adjoin (mem_range_self x))

theorem widen_away (h:R) [IsLocalization.Away h A] (embed:Function.Injective (algebraMap S H)) :
    letI : Algebra S (widened A S H):=(widen (A:=A)).toAlgebra
    IsLocalization.Away (algebraMap R S h) (widened A S H) := by
  let W:=widened A S H
  letI : Algebra S W:=(widen (A:=A)).toAlgebra
  have eql : algebraMap S W (algebraMap R S h)=algebraMap A W (algebraMap R A h) := by
    apply Subtype.ext
    change algebraMap S H (algebraMap R S h)=algebraMap A H (algebraMap R A h)
    rw [←IsScalarTower.algebraMap_apply,←IsScalarTower.algebraMap_apply]
  apply IsLocalization.Away.mk
  · rw [eql]
    exact (IsLocalization.Away.algebraMap_isUnit (S:=A) h).map (algebraMap A W)
  · intro x
    suffices ∀x∈W,∃k:ℕ,∃s:S,x*(algebraMap R H h)^k=algebraMap S H s by
      obtain ⟨k,s,eq⟩:=this x.val x.property
      refine ⟨k,s,Subtype.ext ?_⟩
      change x.val*(algebraMap S H (algebraMap R S h))^k=algebraMap S H s
      rwa [←IsScalarTower.algebraMap_apply]
    intro t ht
    induction ht using adjoin_induction with
    | mem x hx =>
      obtain ⟨s,rfl⟩:=hx
      exact ⟨0,s,by simp⟩
    | algebraMap a =>
      obtain ⟨k,r,e⟩:=IsLocalization.Away.surj h a
      refine ⟨k,algebraMap R S r,?_⟩
      rw [←IsScalarTower.algebraMap_apply R S H,IsScalarTower.algebraMap_apply R A H]
      simpa only [map_mul,map_pow,←IsScalarTower.algebraMap_apply] using congrArg (algebraMap A H) e
    | add x y hx hy ix iy =>
      obtain ⟨k,s,e⟩:=ix; obtain ⟨l,t,f⟩:=iy
      let a:=algebraMap R S h
      refine ⟨k+l,s*a^l+t*a^k,?_⟩
      change (x+y)*(algebraMap R H h)^(k+l)=algebraMap S H (s*a^l+t*a^k)
      simp only [a,map_add,map_mul,map_pow,←IsScalarTower.algebraMap_apply,←e,←f,pow_add]
      ring
    | mul x y hx hy ix iy =>
      obtain ⟨k,s,e⟩:=ix; obtain ⟨l,t,f⟩:=iy
      exact ⟨k+l,s*t,by rw [map_mul,←e,←f,pow_add];ring⟩
  · intro s t eq
    exact ⟨0,by simpa using (embed (congrArg (fun q:W=>q.val) eq))⟩

theorem widened_generators {J:Type} (z:J→S) (gen:adjoin R (range z)=⊤) :
    widened A S H=adjoin A (range (fun i=>algebraMap S H (z i))) := by
  apply le_antisymm
  · apply adjoin_le
    rintro _ ⟨s,rfl⟩
    have hs:s∈adjoin R (range z):=gen ▸ trivial
    let T:=adjoin A (range (fun i=>algebraMap S H (z i)))
    change algebraMap S H s∈T
    induction hs using adjoin_induction with
    | mem x hx => obtain ⟨i,rfl⟩:=hx; exact subset_adjoin (mem_range_self i)
    | algebraMap r => rw [←IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply R A H]; exact T.algebraMap_mem _
    | add x y hx hy ix iy => rw [map_add];exact T.add_mem ix iy
    | mul x y hx hy ix iy => rw [map_mul];exact T.mul_mem ix iy
  · exact adjoin_le (by rintro _ ⟨i,rfl⟩; exact subset_adjoin (mem_range_self (z i)))
end EAC.ResultI.Return14
end
