import IU611RootPairs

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

theorem noVertical (ad : AD M) (hc : Cantor M c) (hs : SubHC M s)
    (j : PointProjection M c s b q p) (eq : Kernel M c q r) (ep : Kernel M c p k) :
    ¬ VerticalMap M c r k := by
  rintro ⟨f,m,same,sep⟩
  obtain ⟨g,hg,ag⟩ := compose m j.point
  obtain ⟨v,d,_,hv,hd,_⟩ := qhc_verified ad
  have e := z.ext v c (fun x => (hv x).trans (hc x).symm)
  subst v
  have ne : c ≠ M.empty := by
    intro e
    obtain ⟨_,h,_⟩ := makeGraph (a:=M.omega) (b:=M.two) (P:=fun _ y => y = M.empty)
      (by apply L.D.binary;repeat' foStep) (fun _ _ => ⟨_,succMem.mpr (.inl (succMem.mpr (.inr rfl))),rfl⟩)
      (fun _ _ _ _ _ _ a b => a.trans b.symm)
    exact z.empty_spec _ (e ▸ (hc _).mpr h)
  obtain ⟨x,hx,_⟩ := z.foundation _ ne
  obtain ⟨t,tc,sm⟩ := hs _ (j.root.2 _ (m.2 x hx).1).1
  have hgt : M.Map g c t := by
    refine ⟨hg.1,?_⟩
    intro y hy
    refine ⟨?_,(hg.2 _ hy).2⟩
    have e := (eq.2 _ _ (m.2 _ hx).1 (m.2 _ hy).1).mp (same _ _ hx hy)
    rw [e] at tc
    rw [ag _ hy]
    exact j.valid _ (m.2 _ hy).1 _ tc
  apply noInjectionPower ad hv hd (omegaOrdinal M)
  apply atMostTrans _ (powersMono sm)
  apply orbitRanges hd hgt
  intro x y hx hy e
  rw [ag _ hx,ag _ hy] at e
  exact sep _ _ hx hy ((ep.2 _ _ (m.2 _ hx).1 (m.2 _ hy).1).mpr e)

theorem simultaneousForward (ad : ADPlus M) (hc : Cantor M c) (hq : Quotient M c d)
    (hs : SubHC M s) (ne : ¬ M.AtMost d s) : Simultaneous M s := by
  by_cases empty : s = M.empty
  · subst s
    exact ⟨_,graph (mapEmpty M M.empty),fun _ m => False.elim (z.empty_spec _ m)⟩
  obtain ⟨_,q,p,j⟩ := projectionsExist hc hs empty
  obtain ⟨r,eq⟩ := kernelExists j.root
  obtain ⟨k,ep⟩ := kernelExists j.point
  obtain ⟨u,_,_,_,_,_,a⟩ := codedRelation ad hc r
  obtain ⟨v,_,_,_,_,_,b⟩ := codedRelation ad hc k
  obtain ⟨w,tag⟩ := tagExists a.1.1 b.1.1
  have o : DoubleCode M c r k u v w := ⟨ad,hc,eq.equiv,ep.equiv,⟨_,_,_,_,_,a⟩,⟨_,_,_,_,_,b⟩,tag,
    eq.noReduction hc hq j.root ne,noVertical ad.ad hc hs j eq ep⟩
  exact rootAssignment o (graph j.root) (graph j.point) eq ep hs j.onto

end IU611.Fusion
