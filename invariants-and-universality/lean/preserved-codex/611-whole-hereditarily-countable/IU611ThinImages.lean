import IU611CountableKernel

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

/-- Both cases on the actual Cantor space. No natural-universe hypothesis. -/
theorem hjorthAlternative (ad : ADPlus M) (hc : Cantor M c) (e : EquivalenceOn M c r) :
    (∃ d f, Separates M c r d f ∧ RealImage M c d ∧
      ∀ θ, IsTheta M c θ → M.mem d θ) ∨ Reduction M c r :=
  (codedAlternative ad hc e).imp_right (fun h => reduceGap ad hc e (fusionGap ad hc e h))

theorem selectedOnS (ad : ADPlus M) (hc : Cantor M c) (hq : Quotient M c q)
    (hs : SubHC M s) (ne : ¬ M.AtMost q s) (k : Kernel M c p r)
    (m : M.Map p c s) (o : M.Onto p c s) :
    ∃ d f b u, Separates M c r d f ∧ RealImage M c d ∧
      (∀ θ, IsTheta M c θ → M.mem d θ) ∧ PatternData M c p s d f b u ∧
      ∃ a, CoveredPart M s b u a ∧ Simultaneous M a ∧
        (a = s ∨ CountableException M s b u) := by
  obtain ⟨_,_,sep,sm,lt⟩ := (hjorthAlternative ad hc k.equiv).resolve_right
    (k.noReduction hc hq m ne)
  obtain ⟨_,_,data⟩ := k.patternData ad hc m o hs sep sm
  exact ⟨_,_,_,_,sep,sm,lt,data,data.assignment sep.1 hs⟩

def NoCell (M : Sets.{u}) [ZF M] (w c r x : M.obj) :=
  ∀ b, OD M w w b → M.sub b c → M.mem x b → ∃ y, M.mem y b ∧ ¬ M.atPair r x y

theorem noCell (m : M.Map p c t) (op : OD M w w p) (k : Kernel M c p r)
    (hx : M.mem x c) (no : ¬ OD M w w (M.app p x)) : NoCell M w c r x := by
  intro b ob sub l
  apply Classical.byContradiction
  intro fail
  apply no
  apply homogeneousOD m op ob l _ sub
  intro y hy
  exact ((k.2 _ _ hx (sub _ hy)).mp (Classical.byContradiction fun ne =>
    fail ⟨y,hy,ne⟩)).symm

def ThinGap (M : Sets.{u}) [ZF M] (c w t : M.obj) :=
  ∃ p r x, M.Map p c t ∧ M.Onto p c t ∧ OD M w w p ∧ OD M w w r ∧
    (∀ y, M.mem y c → Select M t y (M.app p y)) ∧ Kernel M c p r ∧
    EquivalenceOn M c r ∧ ¬ Reduction M c r ∧
    (∃ d f, Separates M c r d f ∧ RealImage M c d ∧
      ∀ θ, IsTheta M c θ → M.mem d θ) ∧
    M.mem x c ∧ ¬ OD M w w (M.app p x) ∧ NoCell M w c r x

theorem thinGap (ad : ADPlus M) (hc : Cantor M c)
    (ot : OD M w w t) (tr : M.isTrans t) (sm : M.AtMost t M.omega)
    (h : Omission M w t) : ThinGap M c w t := by
  obtain ⟨_,_,_,_,minimal,ne,_⟩ := h
  obtain ⟨y,hy,_⟩ := z.foundation _ ne
  obtain ⟨my,ny,_⟩ := (minimal _).mp hy
  obtain ⟨p,m,o,op,v⟩ := realOntoOD hc ot tr sm (fun l => z.empty_spec _ (l ▸ my))
  obtain ⟨r,k⟩ := kernelExists m
  obtain ⟨x,hx,rfl⟩ := o _ my
  have nr := countableKernelSmall ad.ad hc sm m k
  exact ⟨_,_,_,m,o,op,kernelOD hc m op k,v,k,k.equiv,nr,
    (hjorthAlternative ad hc k.equiv).resolve_right nr,hx,ny,noCell m op k hx ny⟩

end IU611.Fusion
