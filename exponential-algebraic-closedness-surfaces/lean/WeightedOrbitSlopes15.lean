module
public import WeightedPhysicalWindow15
public import StrictInitialRays14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Weighted15
variable {Z:Type} {S:Set Z} {x y:Z→ℂ} {a b:ℕ}

def WeightedPairImage (S:Set Z) (x y:Z→ℂ) (a b:ℕ):Prop :=
  ∀z∈S,∀lamb:ℂ,lamb≠0 → ∃w∈S,x w=lamb^a*x z ∧ y w=lamb^b*y z

/-- Any defective weighted pair has finitely many slopes after normalizing
the first block coordinate. This holds for arbitrary positive weights,
nonclosed images, and without assuming irreducibility. -/
theorem finite_weight_slopes (pos:0<a) (act:WeightedPairImage S x y a b)
    (bad:¬Dominant S (fun z=>![x z,y z])) :
    (y '' {z∈S|x z=1}).Finite := by
  classical
  by_contra inf
  apply bad
  intro f hf vanish v
  have slice (c:ℂ) (cn:c≠0) : ∀d:ℂ,f ![c,d]=0 :=by
    obtain ⟨lamb,hlamb⟩:=IsAlgClosed.exists_pow_nat_eq c pos
    have ln:lamb≠0:=fun e=>cn (hlamb ▸ (by simp [e,pos.ne'] : lamb^a=0))
    have st:(fun q:ℂ=>lamb^b*q) '' (y '' {z∈S|x z=1}) |>.Infinite :=
      Set.Infinite.image (mul_right_injective₀ (pow_ne_zero _ ln)).injOn inf
    have poly:UP (fun d:ℂ=>f ![c,d]):=by
      apply hf.path;intro i;fin_cases i
      · exact UP.c c
      · exact UP.x
    apply poly.ext_on (UP.c 0) st
    rintro _ ⟨_,⟨z,⟨zs,one⟩,rfl⟩,rfl⟩
    obtain ⟨w,ws,hx,hy⟩:=act z zs lamb ln
    simpa [hx,hy,one,hlamb] using vanish w ws
  have poly (d:ℂ):UP (fun c:ℂ=>f ![c,d]):=by
    apply hf.path;intro i;fin_cases i
    · exact UP.x
    · exact UP.c d
  have all(d:ℂ):∀c:ℂ,f ![c,d]=0:=(poly d).cofinite (Set.finite_singleton 0)
    (fun c h=>slice c (by simpa using h) d)
  have e:![v 0,v 1]=v:=by funext i;fin_cases i <;> rfl
  exact e ▸ all (v 1) (v 0)

end EAC.ResultI.Weighted15
end
