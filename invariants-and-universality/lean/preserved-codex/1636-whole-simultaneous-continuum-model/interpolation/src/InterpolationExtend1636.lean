import InterpolationGraph1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}

def Extend (P Q : Space s) (ρ : V.obj → V.obj → Prop) (u v x y : V.obj) :=
  ∃ a p q, V.mem a s.base ∧ ρ p q ∧ x = P.plus p (P.scale a u) ∧ y = Q.plus q (Q.scale a v)

variable (h : Stable P Q ρ) (hu : V.mem u P.X) (hv : V.mem v Q.X)

theorem extendDP (P Q : Space s) (u v : V.obj) (d : Internal2 V ρ) :
    Internal2 V (Extend P Q ρ u v) := by
  intro _ _ _ _ h j
  unfold Extend
  apply DP.some; apply DP.some; apply DP.some
  exact (DP.mem DF.here1.up (DF.const _ _)).both ((d DF.here1 (DF.here _)).both
    ((DP.eq h.up.up.up (P.dp DF.here1 (P.ds DF.here1.up (DF.const _ _)))).both
    (DP.eq j.up.up.up (Q.dp (DF.here _) (Q.ds DF.here1.up (DF.const _ _))))))

include h hu hv
theorem Stable.previous (p : ρ x y) : Extend P Q ρ u v x y :=
  ⟨s.z,x,y,s.zero,p,by rw [P.zs hu,P.right (h.1 _ _ p).1],by rw [Q.zs hv,Q.right (h.1 _ _ p).2]⟩

theorem Stable.next : Extend P Q ρ u v u v :=
  ⟨s.e,P.O,Q.O,s.one,h.2.1,by rw [P.unit hu,P.left hu],by rw [Q.unit hv,Q.left hv]⟩

theorem Stable.extend : Stable P Q (Extend P Q ρ u v) := by
  refine ⟨?_,h.previous hu hv h.2.1,?_,?_⟩
  · rintro _ _ ⟨i,p,q,m,w,rfl,rfl⟩
    exact ⟨P.add (h.1 _ _ w).1 (P.smul m hu),Q.add (h.1 _ _ w).2 (Q.smul m hv)⟩
  · rintro _ _ _ _ ⟨i,p,q,m,w,rfl,rfl⟩ ⟨j,r,t,n,z,rfl,rfl⟩
    refine ⟨_,_,_,s.plus m n,h.2.2.1 _ _ _ _ w z,?_,?_⟩
    · rw [P.sum m n hu,P.mix (h.1 _ _ w).1 (P.smul m hu) (h.1 _ _ z).1 (P.smul n hu)]
    rw [Q.sum m n hv,Q.mix (h.1 _ _ w).2 (Q.smul m hv) (h.1 _ _ z).2 (Q.smul n hv)]
  rintro j _ _ n ⟨i,p,q,m,w,rfl,rfl⟩
  refine ⟨_,_,_,s.times n m,h.2.2.2 _ _ _ n w,?_,?_⟩
  · rw [P.prod n m hu,P.dist n (h.1 _ _ w).1 (P.smul m hu)]
  rw [Q.prod n m hv,Q.dist n (h.1 _ _ w).2 (Q.smul m hv)]

theorem Safe.extend (n : Safe P Q ρ) (g : ∀ y, ¬ ρ u y) : Safe P Q (Extend P Q ρ u v) := by
  rintro _ ⟨i,p,q,m,w,d,rfl⟩
  obtain ⟨hp,hq⟩ := h.1 _ _ w
  by_cases z : i = s.z
  · rw [z,P.zs hu,P.right hp] at d
    rw [z,Q.zs hv,Q.right hq]
    exact n _ (d.symm ▸ w)
  obtain ⟨j,k,t⟩ := s.inverse m z
  obtain ⟨r,l,e⟩ := s.neg s.one
  have c := P.sum s.one l hp
  rw [e,P.unit hp,P.zs hp] at c
  have f := P.cancel hp (P.smul l hp) (P.smul m hu) (c.symm.trans d)
  have w' := h.2.2.2 _ _ _ k (h.2.2.2 _ _ _ l w)
  rw [f,←P.prod k m hu,t,P.unit hu] at w'
  exact (g _ w').elim

end Interpolation
end Interval
end IU1636.Relative
