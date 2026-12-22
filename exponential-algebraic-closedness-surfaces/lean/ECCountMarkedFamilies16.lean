module
public import ECCountProperPhysicalCuts16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Cardinal Algebra
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.OrdLift16 StrictCone.Freeze15 StrictCone.Freeze15.Rows StrictInitial Return14
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}{L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}
theorem exists_good_place {a:ℕ}{S:Set (Vec a)} (h:CoordRing S)(hn:h≠0):∃τ:CoordRing S→ₐ[ℂ]ℂ,τ h≠0:=by
  by_contra! none;exact hn (points_separate _ _ (fun x xS=>none (atPoint S x xS)))
theorem live_coeff {a k:ℕ}{S:Set (Vec a)}(D:ChowData S k)(Y:Set (Vec (a+k))){τ:CoordRing S→ₐ[ℂ]ℂ}(ok:D.valid Y τ):∃i,D.A i≠0:=by
  by_contra! all
  obtain ⟨H,hn⟩:=ok.2.2.2.2.1
  apply hn;simp [HEval,all]
structure MarkedFamily (H:Rows h n)(S:Rows k n)(D:PhysicalChow V H S)(f:(Coord n→ℂ)→ℂ) where
  N:ℕ
  Z:Fin N→Set (Vec ((n+h)+k))
  E:Fin N→ChowData (actualBase V H) k
  h₀:CoordRing (actualBase V H)
  nz:h₀≠0
  inj:∀i,Function.Injective (E i).w
  ones:∀i j,(E i).Q j=1
  live:∀i,∃j,(E i).A j≠0
  small:∀i,(E i).d<D.C.d
  valid:∀τ:CoordRing (actualBase V H)→ₐ[ℂ]ℂ,τ h₀≠0→∀i,(E i).valid (Z i) τ
  detects:∀τ:CoordRing (actualBase V H)→ₐ[ℂ]ℂ,τ h₀≠0→∀p∈V,f (coords p)=0→mixedSlot H p=baseSlot _ τ→∃i,residualSlot H S p∈Z i
set_option maxHeartbeats 650000 in
theorem marked_family (F:ResidualFrame L B)(D:PhysicalChow V B.L F.S)(cv:ClosedG V)(iv:Irred V)
    {f:(Coord n→ℂ)→ℂ}(pf:Poly f)(live:∃p∈V,f (coords p)≠0):Nonempty (MarkedFamily B.L F.S D f):=by
  classical
  obtain ⟨m,Z,prop,bad⟩:=original_exceptions F cv pf live
  let base:=actualBase V B.L
  let Y:=residualTotal V B.L F.S
  have yp:=residual_prime cv iv B.L F.S
  have sy:affineBase (a:=n+B.h) (n:=n-B.h) Y=base:=base_of_affine_lift B.L (residualSlot B.L F.S) (fun _ _=>first_append _ _)
  letI:(coordIdeal base).IsPrime:=coordPrime _ (mixed_prime cv iv _)
  let keep(i:Fin m):Prop:=affineBase (a:=n+B.h) (n:=n-B.h) (Z i)=base
  let I:Type:={i:Fin m//keep i}
  let T:Type:={i:Fin m//¬keep i}
  have one (i:I):∃E:ChowData base (n-B.h),Function.Injective E.w ∧(∀j,E.Q j=1) ∧E.d<D.C.d ∧
      ∃h:CoordRing base,h≠0∧(∀τ:CoordRing base→ₐ[ℂ]ℂ,τ h≠0→E.valid (Z i) τ):=by
    have ch:=chow_data (a:=n+B.h) (n:=n-B.h) (Z i) (prop i).1
    dsimp only at ch;rw [show affineBase (a:=n+B.h) (n:=n-B.h) (Z i)=base from i.property] at ch
    obtain ⟨A,deg,a,an,av⟩:=ch
    obtain ⟨E,ed,ei,eo,g,gn,eg⟩:=canonical_chow_data A
    refine ⟨E,ei,eo,?_,a*g,mul_ne_zero an gn,fun τ ok=>?_⟩
    · have lt:=proper_subvariety_degree (prop i).1 yp (prop i).2
      rw [deg,D.degree_identity cv iv] at lt;rw [ed];by_contra! ge
      exact (not_le_of_gt lt) (add_le_add_right (by exact_mod_cast ge : (D.C.d:Cardinal)≤A.d) _)
    · rw [map_mul] at ok;exact eg _ τ (right_ne_zero_of_mul ok) (av τ (left_ne_zero_of_mul ok))
  have gone(i:T):∃h:CoordRing base,h≠0 ∧∀τ:CoordRing base→ₐ[ℂ]ℂ,τ h≠0→baseFibre (Z i) (baseSlot base τ)=∅:=by
    have ne:affineBase (a:=n+B.h) (n:=n-B.h) (Z i)≠affineBase (a:=n+B.h) (n:=n-B.h) Y:=by rw [sy];exact i.property
    have gg:=absent_on_open (prop i).1 (prop i).2.le ne;dsimp only at gg;rw [sy] at gg;exact gg
  choose E ei eo ed a an av using one
  choose g gn gv using gone
  let e:=Fintype.equivFin I
  let h:CoordRing base:=(∏i:I,a i)*(∏i:T,g i)
  have nz:h≠0:=mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _=>an i)) (Finset.prod_ne_zero_iff.mpr (fun i _=>gn i))
  have factors (τ:CoordRing base→ₐ[ℂ]ℂ)(ok:τ h≠0):(∀i,τ (a i)≠0)∧∀i,τ (g i)≠0:=by
    dsimp only [h] at ok;rw [map_mul,map_prod,map_prod] at ok
    exact ⟨fun i=>Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul ok) i (by simp),fun i=>Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ok) i (by simp)⟩
  obtain ⟨σ,σh⟩:=exists_good_place h nz
  refine ⟨⟨_,fun i=>Z (e.symm i).val,fun i=>E (e.symm i),h,nz,fun i=>ei _,fun i=>eo _,fun i=>live_coeff _ _ (av _ σ ((factors _ σh).1 _)),fun i=>ed _,fun τ ok i=>av _ τ ((factors _ ok).1 _),?_⟩⟩
  intro τ ok p pv van s
  obtain ⟨i,hit⟩:=bad p pv van
  by_cases yes:keep i
  · exact ⟨e ⟨i,yes⟩,by simpa using hit⟩
  · have empty:=gv ⟨i,yes⟩ τ ((factors _ ok).2 _)
    have mem:monMap F.S p.2∈baseFibre (Z i) (baseSlot base τ):=by change Fin.append (baseSlot base τ) (monMap F.S p.2)∈Z i;rw [←s];exact hit
    simpa only [empty,notMem_empty] using mem
end EAC.ResultI.Phase15
end

