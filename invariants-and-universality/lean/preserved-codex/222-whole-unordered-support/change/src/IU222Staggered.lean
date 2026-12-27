import IU222MixedLimit
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Likelihood
set_option maxHeartbeats 10000000
variable {G : M.obj} {T : N M → Real M → N M} {x r s E C : Real M}
    {n k m l b i j a : N M} {f : Fn M} {P Q : Real M → Prop} {X Y : Real M → Real M}

variable {d : N M}

theorem base_even (d i : N M) : baseAt 0 (twice d) i = baseAt 0 d (ev i) := by
  refine D.ind (r:=fun j => baseAt 0 (twice d) j = baseAt 0 d (ev j)) ?_ ?_ ?_ i
  · let j := Num.norm (V.root M)
    exact (baseD (Num.const _) (Num.const _) j).eq
      (baseD (Num.const _) (Num.const _) (j.add j))
  · rw [ev0,base_zero,base_zero]
  intro t w
  rw [evS,base_s,base_s,base_s,w,add_assoc]; rfl

theorem base_odd (d i : N M) : baseAt d (twice d) i = baseAt 0 d (S (ev i)) := by
  refine D.ind (r:=fun j => baseAt d (twice d) j = baseAt 0 d (S (ev j))) ?_ ?_ ?_ i
  · let j := Num.norm (V.root M)
    exact (baseD (Num.const _) (Num.const _) j).eq
      (baseD (Num.const _) (Num.const _) (j.add j).s)
  · rw [ev0,base_s,base_zero,base_zero,zp]
  intro t w
  rw [evS,base_s,base_s,base_s,w,add_assoc]; rfl

def EventuallyBand (P : Real M → Prop) (X Y : Real M → Real M) (r s : Real M) (b d : N M) :=
  ∃ a, ∀ i, a ≤ i → Band (pow d) (Part P X Y r s (baseAt b d i) d)

theorem every_pair (e : EventuallyBand P X Y r s 0 (twice d))
    (o : EventuallyBand P X Y r s d (twice d)) :
    ∃ a, ∀ i, a ≤ i → Band (weighted (pow d) (pow d))
      (Part P X Y r s (baseAt 0 d i) (plus d d)) := by
  obtain ⟨a,g⟩ := e
  obtain ⟨b,u⟩ := o
  refine ⟨ev (plus a b),fun i l => ?_⟩
  rw [pow_product]
  obtain ⟨j,rfl|rfl⟩ := parity i
  · rw [← base_even]
    exact g j (ll (leP a b) ((total _ _).resolve_right fun q =>
      nlt l (llt (.inr (next _)) (evlt q))))
  rw [← base_odd]
  exact u j (ll (leQ a b) ((total _ _).resolve_right fun q => nlt l (evlt q)))

end Likelihood
end IU222FO.Decode
