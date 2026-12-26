import CohenChoiceFragment16410

/-! Collapse of a subset of an actual internal ordinal, without a
well-ordering assumption for arbitrary sets. Partial labels agree by
internal Foundation; their union is formed by functional Replacement. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

namespace IU16410.CohenRealization.Weak
open IU11121.Forcing
variable {M : Sets.{0}} {A k : M.obj}

def PartialLabels (M : Sets.{0}) (A k d f : M.obj) : Prop :=
  M.sub d A ∧ Graph M d k f ∧ ∀ x i, M.atPair f x i →
    (∀ y, M.mem y A → M.mem y x → M.mem y d) ∧
    ∀ j, M.mem j i ↔ ∃ y, M.mem y x ∧ M.atPair f y j

private theorem dPartialLabels (law : Fragment M) (A k d f : Nat) :
    D M (fun s => PartialLabels M (s A) (s k) (s d) (s f)) := by
  unfold PartialLabels
  apply Weak.D.both (Weak.D.sub M d A)
  apply Weak.D.both (Weak.D.graph law.toValOperations d k f)
  apply Weak.D.every
  apply Weak.D.every
  apply Weak.D.imp (Weak.D.atPair law.toValOperations (f+2) 1 0)
  apply Weak.D.both
  · apply Weak.D.every
    exact (Weak.D.atom M 0 (A+3)).imp ((Weak.D.atom M 0 2).imp (Weak.D.atom M 0 (d+3)))
  · apply Weak.D.every
    apply Weak.D.iff (Weak.D.atom M 0 1)
    apply Weak.D.some
    exact (Weak.D.atom M 0 3).both (Weak.D.atPair law.toValOperations (f+4) 0 1)

private theorem label_agrees (law : Fragment M) {d f e g x i j : M.obj}
    (h : PartialLabels M A k d f) (q : PartialLabels M A k e g)
    (fi : M.atPair f x i) (gj : M.atPair g x j) : i = j := by
  have dBad : D M (fun s => ∃ a b, M.atPair (s 1) (s 0) a ∧
      M.atPair (s 2) (s 0) b ∧ a ≠ b) := by
    unfold Ne
    apply Weak.D.some
    apply Weak.D.some
    exact (Weak.D.atPair law.toValOperations 3 2 1).both
      ((Weak.D.atPair law.toValOperations 4 2 0).both (Weak.D.equal M 1 0).neg)
  obtain ⟨B,code⟩ := cut law A (push f (env g)) _ dBad
  have read (y) : M.mem y B ↔ M.mem y A ∧ ∃ a b, M.atPair f y a ∧
      M.atPair g y b ∧ a ≠ b := code y
  by_contra ne
  have xB := (read x).mpr ⟨h.1 _ (Graph.fields law.toValOperations h.2.1 fi).1,i,j,fi,gj,ne⟩
  obtain ⟨z,zB,min⟩ := law.foundation B (nonempty_ne law xB)
  obtain ⟨_,u,v,fu,gv,uv⟩ := (read z).mp zB
  have agree {y a b : M.obj} (yz : M.mem y z) (fa : M.atPair f y a) (gb : M.atPair g y b) :
      a = b := by
    by_contra n
    exact min y yz ((read y).mpr ⟨h.1 _ (Graph.fields law.toValOperations h.2.1 fa).1,a,b,fa,gb,n⟩)
  apply uv
  apply law.ext
  intro w
  constructor
  · intro wu
    obtain ⟨y,yz,fy⟩ := ((h.2.2 z u fu).2 w).mp wu
    have ye := (q.2.2 z v gv).1 y (h.1 _ (Graph.fields law.toValOperations h.2.1 fy).1) yz
    obtain ⟨b,gb,_⟩ := q.2.1.2 y ye
    exact ((q.2.2 z v gv).2 w).mpr ⟨y,yz,(agree yz fy gb).symm ▸ gb⟩
  · intro wv
    obtain ⟨y,yz,gy⟩ := ((q.2.2 z v gv).2 w).mp wv
    have yd := (h.2.2 z u fu).1 y (q.1 _ (Graph.fields law.toValOperations q.2.1 gy).1) yz
    obtain ⟨a,fa,_⟩ := h.2.1.2 y yd
    exact ((h.2.2 z u fu).2 w).mpr ⟨y,yz,agree yz fa gy ▸ fa⟩

private def AnyLabel (M : Sets.{0}) : Relation M :=
  fun s x y => ∃ d f, PartialLabels M (s 0) (s 1) d f ∧ M.atPair f x y

private theorem dAnyLabel (law : Fragment M) : Coded M (AnyLabel M) := by
  intro ι x y
  unfold AnyLabel
  apply Weak.D.some
  apply Weak.D.some
  exact (dPartialLabels law (ι 0+2) (ι 1+2) 1 0).both (Weak.D.atPair law.toValOperations 0 (x+2) (y+2))

/-- All coded partial labelings agree and glue by *functional*
Replacement. No Choice-based selector is invoked. -/
theorem maximal_internal_labels (law : Fragment M) (A k : M.obj) :
    ∃ D F, PartialLabels M A k D F ∧ ∀ d f, PartialLabels M A k d f → M.sub d D := by
  have d : D M (fun s => ∃ d f, PartialLabels M (s 1) (s 2) d f ∧ M.mem (s 0) d) := by
    apply Weak.D.some
    apply Weak.D.some
    exact (dPartialLabels law 3 4 1 0).both (Weak.D.atom M 2 1)
  obtain ⟨D,hD⟩ := cut law A (push A (env k)) _ d
  have read (x) : M.mem x D ↔ M.mem x A ∧ ∃ d f, PartialLabels M A k d f ∧ M.mem x d := hD x
  have max (d f) (h : PartialLabels M A k d f) : M.sub d D :=
    fun x hx => (read x).mpr ⟨h.1 _ hx,d,f,h,hx⟩
  let s := push A (env k)
  have total (x) (hx : M.mem x D) : ∃! i, AnyLabel M s x i := by
    obtain ⟨_,d,f,h,xd⟩ := (read x).mp hx
    obtain ⟨i,fi,_⟩ := h.2.1.2 x xd
    refine ⟨i,⟨d,f,h,fi⟩,?_⟩
    rintro j ⟨e,g,q,gj⟩
    exact label_agrees law q h gj fi
  have bound (x i) (_ : M.mem x D) (h : AnyLabel M s x i) : M.mem i k := by
    obtain ⟨d,f,h,p⟩ := h
    exact (Graph.fields law.toValOperations h.2.1 p).2
  obtain ⟨F,gr,entry⟩ := functional_graph law D k (dAnyLabel law) s total bound
  refine ⟨D,F,⟨fun x hx => ((read x).mp hx).1,gr,?_⟩,max⟩
  intro x i p
  obtain ⟨d,f,h,fi⟩ := (entry x (Graph.fields law.toValOperations gr p).1 i).mp p
  have old {x y : M.obj} (a : M.atPair f x y) : M.atPair F x y :=
    (entry x (max d f h _ (Graph.fields law.toValOperations h.2.1 a).1) y).mpr ⟨d,f,h,a⟩
  exact ⟨fun y yA yx => max d f h y ((h.2.2 x i fi).1 y yA yx),fun j => ⟨
    fun ji => by
      obtain ⟨y,yx,fj⟩ := ((h.2.2 x i fi).2 j).mp ji
      exact ⟨y,yx,old fj⟩,
    fun ⟨y,yx,Fj⟩ => by
      have yd := (h.2.2 x i fi).1 y ((read y).mp (Graph.fields law.toValOperations gr Fj).1).1 yx
      obtain ⟨v,fv,_⟩ := h.2.1.2 y yd
      have eq := (Graph.app_eq law.toValOperations gr (old fv)).symm.trans
        (Graph.app_eq law.toValOperations gr Fj)
      exact ((h.2.2 x i fi).2 j).mpr ⟨y,yx,eq ▸ fv⟩⟩⟩

/-- No label can lie strictly above its original input. Otherwise
the internally coded set of bad inputs has a least member, whose
predecessor with that label is an earlier bad input. -/
private theorem label_not_above (law : Fragment M) {D F x i : M.obj}
    (h : PartialLabels M A k D F) (p : M.atPair F x i) : ¬ M.mem x i := by
  intro below
  have d : Weak.D M (fun s => ∃ y, M.atPair (s 1) (s 0) y ∧ M.mem (s 0) y) := by
    apply Weak.D.some
    exact (Weak.D.atPair law.toValOperations 2 1 0).both (Weak.D.atom M 1 0)
  obtain ⟨B,code⟩ := cut law D (env F) _ d
  have read (z) : M.mem z B ↔ M.mem z D ∧ ∃ j, M.atPair F z j ∧ M.mem z j := code z
  have xB := (read x).mpr ⟨(Graph.fields law.toValOperations h.2.1 p).1,i,p,below⟩
  obtain ⟨z,zB,min⟩ := law.foundation B (nonempty_ne law xB)
  obtain ⟨_,j,Fz,zj⟩ := (read z).mp zB
  obtain ⟨w,wz,Fw⟩ := ((h.2.2 z j Fz).2 z).mp zj
  exact min w wz ((read w).mpr ⟨(Graph.fields law.toValOperations h.2.1 Fw).1,z,Fw,wz⟩)

private theorem adjoin_entry (law : Fragment M) (f x i z w : M.obj) :
    M.atPair (adjoin M f (M.ordered x i)) z w ↔ M.atPair f z w ∨ z = x ∧ w = i := by
  unfold Sets.atPair
  exact (adjoin_iff law f (M.ordered x i) (M.ordered z w)).trans
    (or_congr Iff.rfl ⟨law.toValOperations.ordered_injective,fun ⟨rfl,rfl⟩ => rfl⟩)

private theorem extend_graph (law : Fragment M) {d f x i : M.obj}
    (h : Graph M d k f) (xd : ¬ M.mem x d) (ik : M.mem i k) :
    Graph M (adjoin M d x) k (adjoin M f (M.ordered x i)) := by
  constructor
  · intro z hz
    rcases (adjoin_iff law _ _ _).mp hz with old|eq
    · obtain ⟨u,v,ud,vk,e⟩ := h.1 z old
      exact ⟨u,v,(adjoin_iff law _ _ _).mpr (.inl ud),vk,e⟩
    · exact ⟨x,i,(adjoin_iff law _ _ _).mpr (.inr rfl),ik,eq⟩
  · intro z hz
    rcases (adjoin_iff law _ _ _).mp hz with old|rfl
    · obtain ⟨y,p,uniq⟩ := h.2 z old
      refine ⟨y,(adjoin_entry law _ _ _ _ _).mpr (.inl p),?_⟩
      intro w hw
      rcases (adjoin_entry law _ _ _ _ _).mp hw with same|⟨e,_⟩
      · exact uniq w same
      · exact (xd (e ▸ old)).elim
    · refine ⟨i,(adjoin_entry law _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩
      intro w hw
      rcases (adjoin_entry law _ _ _ _ _).mp hw with same|⟨_,e⟩
      · exact (xd (h.fields law.toValOperations same).1).elim
      · exact e

private theorem hcycle (law : Fragment M) {x z : M.obj} (zx : M.mem z x) (xz : M.mem x z) : False := by
  have xP := (law.pair_spec x z x).mpr (.inl rfl)
  obtain ⟨u,hu,min⟩ := law.foundation (M.pair x z) (nonempty_ne law xP)
  rcases (law.pair_spec _ _ _).mp hu with rfl|rfl
  · exact min z zx ((law.pair_spec _ _ _).mpr (.inr rfl))
  · exact min x xz xP

private theorem extend_labels (law : Fragment M) {d f x i : M.obj}
    (h : PartialLabels M A k d f) (xA : M.mem x A) (xd : ¬ M.mem x d) (ik : M.mem i k)
    (before : ∀ y, M.mem y A → M.mem y x → M.mem y d)
    (old : ∀ y, M.mem y d → M.mem y x)
    (chosen : ∀ j, M.mem j i ↔ ∃ y, M.atPair f y j) :
    PartialLabels M A k (adjoin M d x) (adjoin M f (M.ordered x i)) := by
  refine ⟨fun z hz => ((adjoin_iff law _ _ _).mp hz).elim (h.1 z) (fun e => e.symm ▸ xA),
    extend_graph law h.2.1 xd ik,?_⟩
  intro z w Fz
  rcases (adjoin_entry law _ _ _ _ _).mp Fz with q|⟨rfl,rfl⟩
  · have zx := old z (Graph.fields law.toValOperations h.2.1 q).1
    refine ⟨fun y yA yz => (adjoin_iff law _ _ _).mpr (.inl ((h.2.2 z w q).1 y yA yz)),
      fun j => ((h.2.2 z w q).2 j).trans ⟨?_,?_⟩⟩
    · rintro ⟨y,yz,p⟩
      exact ⟨y,yz,(adjoin_entry law _ _ _ _ _).mpr (.inl p)⟩
    · rintro ⟨y,yz,p⟩
      rcases (adjoin_entry law _ _ _ _ _).mp p with p|⟨rfl,_⟩
      · exact ⟨y,yz,p⟩
      · exact (hcycle law zx yz).elim
  · refine ⟨fun y yA yx => (adjoin_iff law _ _ _).mpr (.inl (before y yA yx)),
      fun j => (chosen j).trans ⟨?_,?_⟩⟩
    · rintro ⟨y,p⟩
      exact ⟨y,old y (Graph.fields law.toValOperations h.2.1 p).1,
        (adjoin_entry law _ _ _ _ _).mpr (.inl p)⟩
    · rintro ⟨y,yx,p⟩
      rcases (adjoin_entry law _ _ _ _ _).mp p with q|⟨rfl,_⟩
      · exact ⟨y,q⟩
      · exact (not_self law _ yx).elim

private theorem collapse_exists (law : Fragment M) (hk : M.Ordinal k) (hA : M.sub A k) :
    ∃ F, PartialLabels M A k A F := by
  obtain ⟨D,F,h,max⟩ := maximal_internal_labels law A k
  suffices complete : M.sub A D by
    have eq := law.ext D A fun x => ⟨h.1 x,complete x⟩
    exact ⟨F,eq ▸ h⟩
  intro a aA
  by_contra ad
  obtain ⟨B,hB⟩ := cut law A (env D) (fun s => ¬ M.mem (s 0) (s 1)) ((Weak.D.atom M 0 1).neg)
  have readB (z) : M.mem z B ↔ M.mem z A ∧ ¬ M.mem z D := hB z
  obtain ⟨x,xB,min⟩ := law.foundation B (nonempty_ne law ((readB a).mpr ⟨aA,ad⟩))
  obtain ⟨xA,xd⟩ := (readB x).mp xB
  have xk := hA x xA
  have before (y) (yA : M.mem y A) (yx : M.mem y x) : M.mem y D := by
    by_contra yd
    exact min y yx ((readB y).mpr ⟨yA,yd⟩)
  have old (y) (yd : M.mem y D) : M.mem y x := by
    rcases hk.2.2 _ _ (hA y (h.1 y yd)) xk with e|yx|xy
    · exact (xd (e ▸ yd)).elim
    · exact yx
    · obtain ⟨i,yi,_⟩ := h.2.1.2 y yd
      exact (xd ((h.2.2 y i yi).1 x xA xy)).elim
  obtain ⟨R,hR⟩ := cut law k (env F) (fun s => ∃ y, M.atPair (s 1) y (s 0))
    (Weak.D.some (Weak.D.atPair law.toValOperations 2 0 1))
  have readR (z) : M.mem z R ↔ M.mem z k ∧ ∃ y, M.atPair F y z := hR z
  have lower (j) (jr : M.mem j R) : M.mem j x := by
    obtain ⟨jk,y,Fy⟩ := (readR j).mp jr
    have yd := (Graph.fields law.toValOperations h.2.1 Fy).1
    have yx := old y yd
    rcases hk.2.2 j y jk (hA y (h.1 y yd)) with e|jy|yj
    · exact e.symm ▸ yx
    · exact hk.2.1 _ xk _ yx _ jy
    · exact (label_not_above law h Fy yj).elim
  have down (j) (jr : M.mem j R) (l) (lj : M.mem l j) : M.mem l R := by
    obtain ⟨jk,y,fy⟩ := (readR j).mp jr
    obtain ⟨z,_,fz⟩ := ((h.2.2 y j fy).2 l).mp lj
    exact (readR l).mpr ⟨hk.1 _ jk _ lj,z,fz⟩
  obtain ⟨U,hU⟩ := cut law k (env R) (fun s => ¬ M.mem (s 0) (s 1)) ((Weak.D.atom M 0 1).neg)
  have readU (z) : M.mem z U ↔ M.mem z k ∧ ¬ M.mem z R := hU z
  have xU := (readU x).mpr ⟨xk,fun xr => not_self law x (lower x xr)⟩
  obtain ⟨i,iU,least⟩ := law.foundation U (nonempty_ne law xU)
  obtain ⟨ik,ir⟩ := (readU i).mp iU
  have choose_i (j) : M.mem j i ↔ ∃ y, M.atPair F y j := by
    constructor
    · intro ji
      have jk := hk.1 _ ik _ ji
      have jr : M.mem j R := Classical.byContradiction fun no => least j ji ((readU j).mpr ⟨jk,no⟩)
      exact ((readR j).mp jr).2
    · rintro ⟨y,fy⟩
      have jk := (Graph.fields law.toValOperations h.2.1 fy).2
      have jr := (readR j).mpr ⟨jk,y,fy⟩
      rcases hk.2.2 j i jk ik with e|ji|ij
      · exact (ir (e ▸ jr)).elim
      · exact ji
      · exact (ir (down j jr i ij)).elim
  have newer := extend_labels law h xA xd ik before old choose_i
  exact xd (max _ _ newer x ((adjoin_iff law _ _ _).mpr (.inr rfl)))

/-- Genuine internal order type of every model-internal subset of an
ordinal, using Separation, Foundation and functional Replacement only.
Both the ordinal and its bijection are actual objects of the model. -/
theorem subordinal_equinum_ordinal (law : Fragment M) (hk : M.Ordinal k) (hA : M.sub A k) :
    ∃ b, M.Ordinal b ∧ M.Equinum A b := by
  obtain ⟨F,h⟩ := collapse_exists law hk hA
  obtain ⟨R,hR⟩ := cut law k (env F) (fun s => ∃ y, M.atPair (s 1) y (s 0))
    (Weak.D.some (Weak.D.atPair law.toValOperations 2 0 1))
  have read (z) : M.mem z R ↔ M.mem z k ∧ ∃ y, M.atPair F y z := hR z
  have down (j) (jr : M.mem j R) (l) (lj : M.mem l j) : M.mem l R := by
    obtain ⟨jk,y,fy⟩ := (read j).mp jr
    obtain ⟨z,_,fz⟩ := ((h.2.2 y j fy).2 l).mp lj
    exact (read l).mpr ⟨hk.1 _ jk _ lj,z,fz⟩
  have ord : M.Ordinal R := ⟨down,fun j jr => hk.2.1 j ((read j).mp jr).1,
    fun j l jr lr => hk.2.2 j l ((read j).mp jr).1 ((read l).mp lr).1⟩
  have map := Graph.toMap law.toValOperations h.2.1
  refine ⟨R,ord,F,⟨map.1,fun x hx => ?_⟩,?_ ,?_⟩
  · exact ⟨(read _).mpr ⟨(map.2 x hx).1,x,(map.2 x hx).2⟩,(map.2 x hx).2⟩
  · intro x y hx hy eq
    have fx := (map.2 x hx).2
    have fy := (map.2 y hy).2
    rcases hk.2.2 x y (hA x hx) (hA y hy) with xy|xy|yx
    · exact xy
    · exact (not_self law _ (((h.2.2 y _ fy).2 _).mpr ⟨x,xy,eq ▸ fx⟩)).elim
    · exact (not_self law _ (((h.2.2 x _ fx).2 _).mpr ⟨y,yx,eq.symm ▸ fy⟩)).elim
  · intro i hi
    obtain ⟨_,x,fx⟩ := (read i).mp hi
    exact ⟨x,(Graph.fields law.toValOperations h.2.1 fx).1,Graph.app_eq law.toValOperations h.2.1 fx⟩

end IU16410.CohenRealization.Weak

#print axioms IU16410.CohenRealization.Weak.maximal_internal_labels
#print axioms IU16410.CohenRealization.Weak.subordinal_equinum_ordinal
