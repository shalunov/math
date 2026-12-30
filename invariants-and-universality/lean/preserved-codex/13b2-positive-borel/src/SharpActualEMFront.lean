import SharpActualEMRebase
import SharpActualEMSuffix
import SharpActualEMFirst
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A Y W i j n s t a b c p d v Q D E T γ σ L k : V.obj}
  {H : V.obj → Prop}


/-- The first name decreases from j to i. The entire suffix is
retained, with its original order. Both endpoint names are in Y. -/
structure SharpEMFront (V : ZFCModel.{0}) (Y W i j n s t : V.obj) : Prop where
  base : V.mem i Y
  len : V.mem n V.omega
  zero : V.mem V.empty n
  upper : sharpEMFrameLater V W (fun u => V.mem u Y) i n s
  lower : sharpEMFrameLater V W (fun u => V.mem u Y) i n t
  hi : V.app s V.empty = j
  lo : V.app t V.empty = i
  step : V.mem i j
  rest : ∀ h, V.mem h n → h ≠ V.empty → V.app s h = V.app t h

theorem SharpEMFront.top (f : SharpEMFront V Y W i j n s t) : V.mem j Y :=
  f.hi ▸ (f.upper.2.1 _ f.zero).1

def sharpEMReadPair (V : ZFCModel.{0}) (A W i n s t a b : V.obj) :=
  V.Map a V.omega W ∧ V.Map b V.omega W ∧
    ∀ h, V.mem h V.omega → sharpEMFrameVaries V A i n s t (V.app a h) (V.app b h)

def sharpEMFrontBad (V : ZFCModel.{0}) (A Y W T j p : V.obj) :=
  ∃ i n s t a b, SharpEMFront V Y W i j n s t ∧
    sharpEMReadPair V A W i n s t a b ∧ ¬ (V.atPair T p a ↔ V.atPair T p b)

theorem sharp_actual_em_front_iff (og : V.Ordinal γ) (ag : V.sub A γ)
    (ord : ∀ x, V.mem x Y → V.Ordinal x ∧ V.mem γ x) :
    sharpEMFrameGood V A W D T (fun u => V.mem u Y) ↔
      ∀ j p, V.mem j Y → V.mem p D → ¬ sharpEMFrontBad V A Y W T j p := by
  constructor
  · rintro good j p _ pc ⟨i,n,s,t,a,b,f,⟨am,bm,ab⟩,diff⟩
    exact diff (good i f.base n f.len s t f.upper f.lower a b am bm ab p pc)
  intro no
  apply (sharp_actual_em_tuple_steps og ag ord).mpr
  intro i iy n nw s t ls lt k kn down same a b am bm ab p pc
  obtain ⟨m,r,mw,zero,rm,first,inc,onto⟩ := sharp_actual_em_suffix V nw kn
  obtain ⟨u,w,lu,lw,hi,lo,rest,keep⟩ := sharp_actual_em_rebase (A := A)
    (fun x xy => (ord x xy).1) iy nw ls lt kn down same mw zero rm first inc onto
  have front : SharpEMFront V Y W (V.app t k) (V.app s k) m u w :=
    ⟨(lt.2.1 _ kn).1,mw,zero,lu,lw,hi,lo,down,rest⟩
  exact Classical.byContradiction fun bad => no _ p front.top pc
    ⟨_,_,_,_,_,_,front,⟨am,bm,fun h hw => keep _ _ (ab h hw)⟩,bad⟩

end IU13B2.Dyadic.InternalTree.Loom
