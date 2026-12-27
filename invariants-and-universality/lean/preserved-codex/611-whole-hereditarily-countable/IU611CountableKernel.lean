import IU611PointedOD

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

theorem kernelOD (hc : Cantor M c) (m : M.Map p c t) (op : OD M w w p)
    (k : Kernel M c p r) : OD M w w r := by
  let P := fun c p r => ∀ b, M.mem b r ↔ ∃ x y t, M.mem x c ∧ M.mem y c ∧
    b = M.ordered x y ∧ M.atPair p x t ∧ M.atPair p y t
  have graphP : P c p r := by
    intro b
    constructor
    · intro h
      obtain ⟨x,y,hx,hy,rfl⟩ := k.1 _ h
      have e := (k.2 _ _ hx hy).mp h
      refine ⟨_,_,_,hx,hy,rfl,(m.2 _ hx).2,?_⟩
      rw [e]
      exact (m.2 _ hy).2
    rintro ⟨_,_,_,hx,hy,rfl,i,j⟩
    exact (k.2 _ _ hx hy).mpr ((val (graph m) i).2.symm.trans (val (graph m) j).2)
  apply odFromTwo (cantorOD w hc) op (P:=P)
  · intro α Δ C P' R hc hp hr;unfold P;repeat' pureStep
  exact fun _ => ⟨fun g => z.ext _ _ (fun i => (g i).trans (graphP i).symm),fun e => e.symm ▸ graphP⟩

theorem countableKernelSmall (ad : AD M) (hc : Cantor M c) (sm : M.AtMost t M.omega)
    (m : M.Map p c t) (k : Kernel M c p r) : ¬ Reduction M c r := by
  obtain ⟨v,q,_,hv,hq,_⟩ := qhc_verified ad
  obtain rfl := z.ext v c (fun x => (hv x).trans (hc x).symm)
  apply k.noReduction hc hq m
  intro inj
  have sub : M.sub M.omega (M.power M.omega) :=
    fun _ l => (z.power_spec ..).mpr (omegaTrans M _ l)
  exact noInjectionPower ad hc hq (omegaOrdinal M)
    (atMostTrans (atMostTrans inj sm) (subsetInj sub))

theorem homogeneousOD (m : M.Map p c t) (op : OD M w w p)
    (ob : OD M w w b) (hx : M.mem x b)
    (k : ∀ y, M.mem y b → M.app p y = M.app p x) (sub : M.sub b c) :
    OD M w w (M.app p x) := by
  apply odFromTwo op ob (P:=fun p b t => ∃ y, M.mem y b ∧ M.atPair p y t)
  · intro α Δ P B Y hp hb hy;repeat' pureStep
  intro y
  constructor
  · rintro ⟨_,h,v⟩
    exact (val (graph m) v).2.trans (k _ h)
  rintro rfl
  exact ⟨_,hx,(m.2 _ (sub _ hx)).2⟩

end IU611.Fusion
