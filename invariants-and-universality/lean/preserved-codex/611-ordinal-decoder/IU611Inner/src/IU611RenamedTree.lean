import IU611Renaming

/-! Initial segments, complement nodes, leaf labels and well-foundedness
of the renamed tree. -/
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

theorem Renaming.root (k : Renaming M d t a p h) (rt : M.mem M.empty t) :
    M.app h M.empty = M.empty :=
  graphExt (graph (k.lengths _ rt _ (mapEmpty M d))) (graph (mapEmpty M a))
    (fun _ hi => (z.empty_spec _ hi).elim)

theorem Renaming.tree (k : Renaming M d t a p h) (tree : SyntaxTree M d t l f n)
    (oa : M.Ordinal a) (bp : M.sub b p) (mp : M.sub m p)
    (ble : ∀ s, M.mem s t → (M.mem (M.app h s) b ↔ M.mem s l))
    (mne : ∀ s, M.mem s t → (M.mem (M.app h s) m ↔ M.mem s n))
    (hg : GraphOn M g b) (gl : ∀ s, M.mem s l → M.app g (M.app h s) = M.app f s) :
    SyntaxTree M a p b g m := by
  obtain ⟨_,rt,word,down,wf,lt,_,_,leaf,neg⟩ := tree
  refine ⟨oa,?_,?_,?_,?_,bp,mp,hg,?_,?_⟩
  · exact k.root rt ▸ (k.maps.2 _ rt).1
  · intro u hu
    obtain ⟨s,hs,rfl⟩ := k.onto _ hu
    obtain ⟨_,i,w⟩ := word _ hs
    exact ⟨_,i,k.lengths _ hs _ w⟩
  · intro u hu v hv sub
    obtain ⟨s,hs,rfl⟩ := k.onto _ hu
    obtain ⟨i,_,w⟩ := word _ hs
    obtain ⟨j,hj,q⟩ := hv
    have len := k.lengths _ hs _ w
    have le := subDom q len sub
    obtain ⟨l,ml,sl⟩ := restrictMap w le
    have hl := down s hs l ⟨_,hj,ml⟩ sl
    have eq := subExtMap q (k.lengths _ hl _ ml) len sub ((k.initial _ _ hl hs).mpr sl)
    exact eq.symm ▸ (k.maps.2 _ hl).1
  · intro u sub ne
    obtain ⟨v,hv⟩ := separate t (P:=fun s => ∃ y, M.atPair h s y ∧ M.mem y u) (by fo)
    have hit (s) (hs : M.mem s t) : M.mem s v ↔ M.mem (M.app h s) u := by
      rw [hv]
      constructor
      · rintro ⟨_,y,e,hy⟩
        rw [(val (graph k.maps) e).2] at hy
        exact hy
      exact fun m => ⟨hs,_,(k.maps.2 _ hs).2,m⟩
    obtain ⟨x,hx,_⟩ := z.foundation _ ne
    obtain ⟨i,hi,rfl⟩ := k.onto _ (sub _ hx)
    have sv : M.sub v t := fun _ a => ((hv _).mp a).1
    obtain ⟨s,hs,min⟩ := wf v sv (fun e => z.empty_spec _ (e ▸ (hit _ hi).mpr hx))
    refine ⟨_,(hit _ (sv _ hs)).mp hs,fun y hy l => ?_⟩
    obtain ⟨q,hq,rfl⟩ := k.onto _ (sub _ hy)
    exact min _ ((hit _ hq).mpr hy) ((k.children _ _ (sv _ hs) hq).mp l)
  · intro u hu
    obtain ⟨s,hs,rfl⟩ := k.onto _ (bp _ hu)
    have sl := (ble _ hs).mp hu
    obtain ⟨w,e⟩ := leaf s sl
    rw [gl _ sl]
    refine ⟨w,fun v hv y => ?_⟩
    obtain ⟨q,hq,rfl⟩ := k.onto _ hv
    exact e _ hq ((k.children _ _ hs hq).mp y)
  intro u hu
  obtain ⟨s,hs,rfl⟩ := k.onto _ (mp _ hu)
  obtain ⟨ne,w,hw,l,q⟩ := neg _ ((mne _ hs).mp hu)
  refine ⟨fun e => ne ((ble _ hs).mp e),_,(k.maps.2 _ hw).1,(k.children _ _ hs hw).mpr l,
    fun v hv e => ?_⟩
  obtain ⟨i,hi,rfl⟩ := k.onto _ hv
  exact congrArg (M.app h) (q i hi ((k.children _ _ hs hi).mp e))

end IU611.L
