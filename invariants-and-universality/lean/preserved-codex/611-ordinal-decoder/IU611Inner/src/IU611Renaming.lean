import IU611Alphabet

/-! Transport of the pruned tree by the order isomorphism of the
alphabet. The renaming preserves lengths, initial segments and children
in both directions, hence the internal tree axiom for arbitrary subsets. -/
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

structure Renaming (M : Sets.{u}) (d t a p h : M.obj) : Prop where
  maps : M.Map h t p
  inj : M.InjOn h t
  onto : M.Onto h t p
  lengths : ∀ s, M.mem s t → ∀ i, M.Map s i d → M.Map (M.app h s) i a
  initial : ∀ s u, M.mem s t → M.mem u t → (M.sub (M.app h s) (M.app h u) ↔ M.sub s u)
  children : ∀ s u, M.mem s t → M.mem u t →
    (Child M a (M.app h s) (M.app h u) ↔ Child M d s u)

theorem renameExists (tree : SyntaxTree M d t l f n) (al : Alphabet M t d b)
    (m : M.Map g b a) (inj : M.InjOn g b) : ∃ p h, Renaming M d t a p h := by
  let R := fun s v => ∃ i, M.Map s i d ∧ M.Map v i a ∧
    ∀ j, M.mem j i → ∃ x y, M.atPair s j x ∧ M.atPair g x y ∧ M.atPair v j y
  have dr : D (Context.base M).plus (fun x => R x.1 x.2) := by unfold R;fo
  have ex (s) (hs : M.mem s t) : ∃ v, R s v ∧ ∀ w, R s w → w = v := by
    obtain ⟨i,_,ms⟩ := tree.2.2.1 _ hs
    have mb : M.Map s i b := ⟨ms.1,fun _ k =>
      ⟨al.2 _ hs _ _ (ms.2 _ k).2,(ms.2 _ k).2⟩⟩
    obtain ⟨v,hv,k⟩ := compose mb m
    refine ⟨v,⟨_,ms,hv,fun j hj => ⟨_,_,(ms.2 _ hj).2,(m.2 _ (mb.2 _ hj).1).2,?_⟩⟩,?_⟩
    · rw [←k _ hj];exact (hv.2 _ hj).2
    rintro w ⟨r,h,hw,e⟩
    obtain rfl := mapDom h ms
    apply graphExt (graph hw) (graph hv)
    intro j hj
    obtain ⟨x,y,p,q,r⟩ := e _ hj
    rw [(val (graph ms) p).2] at q
    rw [k _ hj,←(val (graph m) q).2,(val (graph hw) r).2]
  obtain ⟨h,gh,k⟩ := buildGraph t (R:=R) dr ex
  obtain ⟨p,hp⟩ := rangeExists gh
  have maps : M.Map h t p := ⟨gh.1,fun _ hs => ⟨(hp _).mpr ⟨_,hs,gh.2 _ hs⟩,gh.2 _ hs⟩⟩
  have len (s) (hs : M.mem s t) (i) (ms : M.Map s i d) : M.Map (M.app h s) i a := by
    obtain ⟨_,m',p,_⟩ := k _ hs
    rw [mapDom ms m'];exact p
  have valH (s) (hs : M.mem s t) (i) (ms : M.Map s i d) (j) (hj : M.mem j i) :
      M.app (M.app h s) j = M.app g (M.app s j) := by
    obtain ⟨_,m',p,e⟩ := k _ hs
    obtain rfl := mapDom ms m'
    obtain ⟨x,y,r,q,z⟩ := e _ hj
    rw [(val (graph ms) r).2] at q
    exact (val (graph p) z).2.symm.trans (val (graph m) q).2
  have init (s u) (hs : M.mem s t) (hu : M.mem u t) :
      M.sub (M.app h s) (M.app h u) ↔ M.sub s u := by
    obtain ⟨i,_,ms⟩ := tree.2.2.1 _ hs
    obtain ⟨j,_,mu⟩ := tree.2.2.1 _ hu
    have l := len s hs i ms
    have r := len u hu j mu
    constructor
    · intro sub
      have le := subDom l r sub
      apply mapSub ms mu le
      intro x hx
      have eq := restricted (graph r) (graph l) sub hx
      rw [valH _ hs _ ms _ hx,valH _ hu _ mu _ (le _ hx)] at eq
      exact inj _ _ (al.2 _ hs _ _ (ms.2 _ hx).2) (al.2 _ hu _ _ (mu.2 _ (le _ hx)).2) eq
    intro sub
    have le := subDom ms mu sub
    apply mapSub l r le
    intro x hx
    rw [valH _ hs _ ms _ hx,valH _ hu _ mu _ (le _ hx),
      restricted (graph mu) (graph ms) sub hx]
  refine ⟨_,_,maps,?_,?_,len,init,?_⟩
  · intro s u hs hu eq
    exact subExt ((init _ _ hs hu).mp (by rw [eq];exact subRefl _))
      ((init _ _ hu hs).mp (by rw [eq];exact subRefl _))
  · intro v hv
    obtain ⟨s,hs,e⟩ := (hp _).mp hv
    exact ⟨_,hs,(val gh e).2.symm⟩
  intro s u hs hu
  rw [Child,Child,init _ _ hs hu]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨i,hi,mx,my⟩
    obtain ⟨j,_,ms⟩ := tree.2.2.1 _ hs
    obtain ⟨r,_,mu⟩ := tree.2.2.1 _ hu
    rw [mapDom (len _ hs _ ms) mx] at ms
    rw [mapDom (len _ hu _ mu) my] at mu
    exact ⟨_,hi,ms,mu⟩
  rintro ⟨i,hi,l,r⟩
  exact ⟨_,hi,len _ hs _ l,len _ hu _ r⟩

theorem Renaming.send (k : Renaming M d t a p h) (sub : M.sub u t) :
    ∃ w, M.sub w p ∧ ∀ s, M.mem s t → (M.mem (M.app h s) w ↔ M.mem s u) := by
  obtain ⟨w,hw⟩ := separate p (P:=fun x => ∃ i, M.mem i u ∧ M.atPair h i x) (by fo)
  refine ⟨w,fun _ l => ((hw _).mp l).1,fun s hs => ?_⟩
  rw [hw]
  constructor
  · rintro ⟨_,i,hi,e⟩
    rw [k.inj _ _ hs (sub _ hi) (val (graph k.maps) e).2]
    exact hi
  exact fun hi => ⟨(k.maps.2 _ hs).1,_,hi,(k.maps.2 _ hs).2⟩

theorem Renaming.label (k : Renaming M d t a p h) (sub : M.sub l t)
    (m : GraphOn M f l) (le : M.sub b p)
    (e : ∀ s, M.mem s t → (M.mem (M.app h s) b ↔ M.mem s l)) :
    ∃ g, GraphOn M g b ∧ ∀ s, M.mem s l → M.app g (M.app h s) = M.app f s := by
  let R := fun u y => ∃ s, M.atPair h s u ∧ M.atPair f s y
  have ex (u) (hu : M.mem u b) : ∃ y, R u y ∧ ∀ w, R u w → w = y := by
    obtain ⟨s,hs,rfl⟩ := k.onto _ (le _ hu)
    refine ⟨_,⟨_,(k.maps.2 _ hs).2,m.2 _ ((e _ hs).mp hu)⟩,?_⟩
    rintro w ⟨i,hi,v⟩
    rw [k.inj _ _ hs (val (graph k.maps) hi).1 (val (graph k.maps) hi).2]
    exact (val m v).2
  obtain ⟨g,hg,q⟩ := buildGraph b (R:=R) (by unfold R;fo) ex
  refine ⟨g,hg,fun s hs => ?_⟩
  obtain ⟨i,hi,v⟩ := q _ ((e _ (sub _ hs)).mpr hs)
  have eq := k.inj _ _ (sub _ hs) (val (graph k.maps) hi).1 (val (graph k.maps) hi).2
  subst i
  exact (val m v).2

end IU611.L
