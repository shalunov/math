import IU611RenamedTree

/-! Locality for L(P(C)). Rather than bound each individual branching
degree by a Wadge ordinal, parameterize entire paths of the pruned code
by real sequences. The union of all used symbols is then a real image
itself. This proves the locality needed here directly. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}
variable {E : Context M α} {p q v w h k s : M.obj}
variable {l n u r m : M.obj}

omit z in
theorem Renaming.eval (k : Renaming M d t a p h)
    (ble : ∀ s, M.mem s t → (M.mem (M.app h s) b ↔ M.mem s l))
    (mne : ∀ s, M.mem s t → (M.mem (M.app h s) m ↔ M.mem s n))
    (gl : ∀ s, M.mem s l → M.app g (M.app h s) = M.app f s)
    (ev : Evaluation M d t l f n x v) (sub : M.sub w p)
    (ve : ∀ s, M.mem s t → (M.mem (M.app h s) w ↔ M.mem s v)) :
    Evaluation M a p b g m x w := by
  refine ⟨sub,fun y hy => ?_⟩
  obtain ⟨s,hs,rfl⟩ := k.onto _ hy
  rw [ve _ hs,ev.2 _ hs,ble _ hs,mne _ hs]
  apply or_congr
  · apply and_congr_right
    intro sl
    rw [gl _ sl]
  apply or_congr
  · apply and_congr_right
    intro _
    constructor
    · rintro ⟨q,hq,l,e⟩
      exact ⟨_,(k.maps.2 _ hq).1,(k.children _ _ hs hq).mpr l,fun j => e ((ve _ hq).mp j)⟩
    rintro ⟨u,hu,l,e⟩
    obtain ⟨q,hq,rfl⟩ := k.onto _ hu
    exact ⟨_,hq,(k.children _ _ hs hq).mp l,fun j => e ((ve _ hq).mpr j)⟩
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨q,hq,l,e⟩
    exact ⟨_,(k.maps.2 _ hq).1,(k.children _ _ hs hq).mpr l,(ve _ hq).mpr e⟩
  rintro ⟨u,hu,l,e⟩
  obtain ⟨q,hq,rfl⟩ := k.onto _ hu
  exact ⟨_,hq,(k.children _ _ hs hq).mp l,(ve _ hq).mp e⟩

theorem Renaming.code (k : Renaming M d t a p h) (oa : M.Ordinal a)
    (orig : CodeFor M r d t l f n) : ∃ b g m, CodeFor M r a p b g m := by
  have tree := orig.1
  obtain ⟨_,rt,_,_,_,lt,nt,hf,_,_⟩ := id tree
  obtain ⟨b,bp,ble⟩ := k.send lt
  obtain ⟨m,mp,mne⟩ := k.send nt
  obtain ⟨g,hg,gl⟩ := k.label lt hf bp ble
  refine ⟨b,g,m,k.tree tree oa bp mp ble mne hg gl,fun x hx => ?_⟩
  obtain ⟨v,hv,e⟩ := orig.2 _ hx
  obtain ⟨w,sub,ve⟩ := k.send hv.1
  have l := ve _ rt
  rw [k.root rt] at l
  exact ⟨_,k.eval ble mne gl hv sub ve,l.trans e⟩

theorem localCode (hc : Cantor M c) (bor : InfinityBorel M a) : BoundedCode M a c := by
  obtain ⟨d,t,l,f,n,tree,k⟩ := bor
  obtain ⟨u,b,g,m,sm,q⟩ := prune hc (show CodeFor M a d t l f n from ⟨tree,k⟩)
  obtain ⟨r,al,sr⟩ := support hc q.1 sm
  obtain ⟨e,i,oe,hi,inj,o⟩ := rankSubset tree.1 al.1
  obtain ⟨p,h,rn⟩ := renameExists q.1 al hi inj
  obtain ⟨l',f',n',k'⟩ := rn.code oe q
  exact ⟨e,p,l',f',n',sr.forward hi o,k'⟩

theorem Shared.positive {N : Sets.{u}} [zn : ZF N] {j : Inclusion N M} {C : N.obj}
    (h : Shared j C) (ad : ADPlus M) : ADPlus N := by
  refine ⟨h.ad ad.ad,h.dc ad.dc,h.ordinal ad.ad ad.ordinal,fun b sub => ?_⟩
  have real (x) (hx : M.mem x (j.up b)) : Baire M x := by
    obtain ⟨y,hy,rfl⟩ := (j.members _ _).mp hx
    rw [Baire,←j.omega]
    exact j.mapUp (sub _ hy)
  exact h.borel (h.ad ad.ad) (localCode h.same (ad.borel _ real))

end IU611.L
