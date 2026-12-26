import ICSeries

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {X m i j k f g s u v r : V} {D : V → Prop}

def pairAdd (z w m : V) :=
  ∀ a b c x y r, G m a x → G m b y → G m c r →
    (∀ t, e t a → ¬ e t b) → (∀ t, e t c ↔ e t a ∨ e t b) → plus z w x y r

namespace ZF
variable (h : ZF z w)
include h

theorem twoTerms (ca : countablyAdditive z w D m) : pairAdd z w m := by
  have : Nonempty V := ⟨z⟩
  intro a b c x y r ax by' cr dj un
  obtain ⟨j,nj,sj⟩ := h.next h.zero
  have nz := h.neZero ((sj z).mpr (.inr rfl))
  obtain ⟨k,nk,sk⟩ := h.next nj
  let P := fun i t => (i = z ∧ t = a) ∨ (i = j ∧ t = b) ∨ (i ≠ z ∧ i ≠ j ∧ t = z)
  obtain ⟨f,ff,pf⟩ := h.assign w P (by fm) D (by
    intro i _
    by_cases iz : i = z
    · subst i
      exact ⟨a,.inl ⟨rfl,rfl⟩,fun t ht => by simpa [P,nz.symm] using ht⟩
    by_cases ij : i = j
    · subst i
      exact ⟨b,.inr (.inl ⟨rfl,rfl⟩),fun t ht => by simpa [P,nz] using ht⟩
    exact ⟨z,.inr (.inr ⟨iz,ij,rfl⟩),fun t ht => by simpa [P,iz,ij] using ht⟩) (by
    rintro _ _ _ (⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,_,rfl⟩)
    · exact (ca.1.typed ax).1
    · exact (ca.1.typed by').1
    · exact (ca.1.typed ca.2.1).1)
  have za := (pf _ _).mpr ⟨h.zero,.inl ⟨rfl,rfl⟩⟩
  have jb := (pf _ _).mpr ⟨nj,.inr (.inl ⟨rfl,rfl⟩)⟩
  have live {i t v : V} (iv : G f i v) (tv : e t v) :
      (i = z ∧ e t a) ∨ (i = j ∧ e t b) := by
    rcases ((pf _ _).mp iv).2 with ⟨eq,rfl⟩ | ⟨eq,rfl⟩ | ⟨_,_,rfl⟩
    · exact .inl ⟨eq,tv⟩
    · exact .inr ⟨eq,tv⟩
    · exact (h.empty _ tv).elim
  have ds : disjointSeq f := by
    intro p q u v pu qv ne t tu tv
    rcases live pu tu with ⟨pz,ta⟩|⟨pj,tb⟩ <;>
      rcases live qv tv with ⟨qz,ta'⟩|⟨qj,tb'⟩
    · exact ne (pz.trans qz.symm)
    · exact dj _ ta tb'
    · exact dj _ ta' tb
    · exact ne (pj.trans qj.symm)
  have uf : unionSeq w f c := by
    intro t
    rw [un]
    exact ⟨Or.rec (fun ta => ⟨z,a,h.zero,za,ta⟩) (fun tb => ⟨j,b,nj,jb,tb⟩),
      fun ⟨_,_,_,iv,tv⟩ => (live iv tv).imp And.right And.right⟩
  obtain ⟨s,⟨fs,sz,step⟩,us⟩ := ca.2.2 f c r ff ds uf cr
  obtain ⟨v,jv⟩ := fs.val nj
  have vx := h.zeroLeft (step _ _ _ _ _ _ sj za ax sz jv) (ca.1.typed ax).2
  subst v
  obtain ⟨d,kd⟩ := fs.val nk
  have add := step _ _ _ _ _ _ sk jb by' jv kd
  have alln := h.induct (fun i => i = z ∨ i = j ∨ G s i d) (by fm) (.inl rfl) (by
    intro i n ni sn hyp
    rcases hyp with rfl|rfl|id
    · exact .inr (.inl (h.uniqueSucc sn sj))
    · exact .inr (.inr (h.uniqueSucc sk sn ▸ kd))
    by_cases iz : i = z
    · subst i; exact .inr (.inl (h.uniqueSucc sn sj))
    by_cases ij : i = j
    · subst i; exact .inr (.inr (h.uniqueSucc sk sn ▸ kd))
    obtain ⟨v,nv⟩ := fs.val (h.nextMem ni sn)
    have i0 := (pf i z).mpr ⟨ni,.inr (.inr ⟨iz,ij,rfl⟩)⟩
    have eq := h.zeroRight (step _ _ _ _ _ _ sn i0 ca.2.1 id nv) add.1
    exact .inr (.inr (eq ▸ nv)))
  have xd := (h.addIncl add (ca.1.typed ax).2 (ca.1.typed by').2).1
  have rd : r = d := by
    apply h.ext
    intro t
    rw [us]
    refine ⟨?_,fun td => ⟨k,d,nk,kd,td⟩⟩
    rintro ⟨i,u,ni,iu,tu⟩
    rcases alln _ ni with rfl|rfl|id
    · exact (h.empty _ (fs.unique iu sz ni ▸ tu)).elim
    · exact xd _ (fs.unique iu jv ni ▸ tu)
    · exact fs.unique iu id ni ▸ tu
  exact rd.symm ▸ add

theorem incMono (F : Field w X D) (ca : countablyAdditive z w D m)
    (add : pairAdd z w m) (ma : G m a x) (mb : G m b y) (ab : sub a b) : sub x y := by
  obtain ⟨da,cx⟩ := ca.1.typed ma
  obtain ⟨db,_⟩ := ca.1.typed mb
  obtain ⟨c,dc,cv⟩ := h.fieldDiff F db da
  obtain ⟨r,mc⟩ := ca.1.val dc
  have p := add a c b x r y ma mc mb
    (fun t ta tc => ((cv _).mp tc).2 ta)
    (fun t => by have m' := ab t; rw [cv]; tauto)
  exact (h.addIncl p cx (ca.1.typed mc).2).1

theorem law_iff_countablyAdditive (F : Field w X D) :
    law z w D m ↔ countablyAdditive z w D m := by
  have : Nonempty V := ⟨z⟩
  refine ⟨h.countablyAdditive_of_law F,?_⟩
  intro ca
  have add := h.twoTerms ca
  refine ⟨ca.1,ca.2.1,add,?_⟩
  intro f a r ff uf ar gr
  obtain ⟨g,fg,pg⟩ := h.prefixes F ca.1 ca.2.1 ff
  let fresh := fun i d => ∀ t, e t d ↔
    (∃ b, G f i b ∧ e t b) ∧ ¬ (∃ c, G g i c ∧ e t c)
  have step {i b c d : V} (ib : G f i b) (ic : G g i c) :
      fresh i d ↔ difference b c d := by
    have ni := (ff.typed ib).1
    have p (t : V) : (∃ u, G f i u ∧ e t u) ↔ e t b :=
      ⟨fun ⟨_,gu,tu⟩ => ff.unique gu ib ni ▸ tu,fun t => ⟨b,ib,t⟩⟩
    have q (t : V) : (∃ u, G g i u ∧ e t u) ↔ e t c :=
      ⟨fun ⟨_,gu,tu⟩ => fg.unique gu ic ni ▸ tu,fun t => ⟨c,ic,t⟩⟩
    simp only [fresh,difference,p,q]
  obtain ⟨v,fv,pv⟩ := h.assign w fresh (by fm) D (by
    intro i ni
    obtain ⟨b,ib⟩ := ff.val ni
    obtain ⟨c,ic⟩ := fg.val ni
    obtain ⟨d,_,dd⟩ := h.fieldDiff F (ff.typed ib).2 (fg.typed ic).2
    exact ⟨d,(step ib ic).mpr dd,fun x hx => h.ext fun t =>
      (((step ib ic).mp hx) t).trans (dd t).symm⟩) (by
    intro i d ni fi
    obtain ⟨b,ib⟩ := ff.val ni
    obtain ⟨c,ic⟩ := fg.val ni
    obtain ⟨x,dx,dd⟩ := h.fieldDiff F (ff.typed ib).2 (fg.typed ic).2
    have eq : d = x := h.ext fun t => (((step ib ic).mp fi) t).trans (dd t).symm
    exact eq.symm ▸ dx)
  have dis {i j b c t : V} (ij : e i j) (ib : G v i b) (jc : G v j c)
      (tb : e t b) (tc : e t c) : False := by
    obtain ⟨d,id,td⟩ := ((((pv _ _).mp ib).2 _).mp tb).1
    obtain ⟨x,jx⟩ := fg.val (fv.typed jc).1
    exact ((((pv _ _).mp jc).2 _).mp tc).2
      ⟨x,jx,(((pg _ _).mp jx).2 t).mpr ⟨i,d,ij,id,td⟩⟩
  have ds : disjointSeq v := by
    intro i j b c ib jc ne t tb tc
    rcases h.tri (fv.typed ib).1 (fv.typed jc).1 with ij|eq|ji
    · exact dis ij ib jc tb tc
    · exact ne eq
    · exact dis ji jc ib tc tb
  have uv : unionSeq w v a := by
    intro t
    rw [uf]
    constructor
    · intro tm
      obtain ⟨i,ni,ti,least⟩ := h.subsetLeast (fun j => ∃ b, G f j b ∧ e t b) (by fm)
        (by obtain ⟨j,b,nj,jb,tb⟩ := tm; exact ⟨j,nj,b,jb,tb⟩)
      obtain ⟨d,id⟩ := fv.val ni
      refine ⟨i,d,ni,id,(((pv _ _).mp id).2 _).mpr ⟨ti,?_⟩⟩
      rintro ⟨c,ic,tc⟩
      obtain ⟨j,b,ji,jb,tb⟩ := (((pg _ _).mp ic).2 t).mp tc
      exact least j ji ⟨b,jb,tb⟩
    · rintro ⟨i,d,ni,id,td⟩
      obtain ⟨b,ib,tb⟩ := ((((pv _ _).mp id).2 _).mp td).1
      exact ⟨i,b,ni,ib,tb⟩
  obtain ⟨s,⟨fs,sz,sum⟩,us⟩ := ca.2.2 v a r fv ds uv ar
  have exactSum := h.induct (fun i => ∀ b x, G g i b → G m b x → G s i x) (by fm) (by
    intro b x zb bx
    have eq := h.prefixUnique ((pg _ _).mp zb).2 (h.prefixZero f)
    subst b
    exact ca.1.unique ca.2.1 bx (ca.1.typed bx).1 ▸ sz) (by
    intro i j ni ij ih c x jc cx
    obtain ⟨b,ib⟩ := fg.val ni
    obtain ⟨d,id⟩ := ff.val ni
    obtain ⟨u,iu⟩ := fv.val ni
    have ud := (step id ib).mp ((pv _ _).mp iu).2
    have pb := ((pg _ _).mp ib).2
    have pc := ((pg _ _).mp jc).2
    obtain ⟨y,by'⟩ := ca.1.val (fg.typed ib).2
    obtain ⟨t,ut⟩ := ca.1.val (fv.typed iu).2
    obtain ⟨o,jo⟩ := fs.val (fg.typed jc).1
    have sm := sum i j u t y o ij iu ut (ih _ _ ib by') jo
    have p : plus z w y t x := by
      refine add b u c y t x by' ut cx (fun v tv vu => ((ud _).mp vu).2 tv) ?_
      obtain ⟨l,hl⟩ := h.union b d
      have eq := h.prefixUnique (prefixNext ff ij pb id hl) pc
      subst l
      intro v
      rw [hl,ud]
      tauto
    exact h.plusUnique sm p ▸ jo)
  intro t
  rw [us]
  constructor
  · rintro ⟨i,x,ni,ix,tx⟩
    obtain ⟨b,ib⟩ := ff.val ni
    obtain ⟨c,ic⟩ := fg.val ni
    obtain ⟨y,by'⟩ := ca.1.val (ff.typed ib).2
    obtain ⟨s',cs⟩ := ca.1.val (fg.typed ic).2
    have cb : sub c b := by
      intro v vc
      obtain ⟨k,d,ki,kd,vd⟩ := (((pg _ _).mp ic).2 v).mp vc
      exact gr k i d b ki kd ib v vd
    exact ⟨i,b,y,ib,by',h.incMono F ca add cs by' cb _
      (fs.unique ix (exactSum i ni c s' ic cs) ni ▸ tx)⟩
  · rintro ⟨i,b,y,ib,by',ty⟩
    obtain ⟨j,nj,sj⟩ := h.next (ff.typed ib).1
    obtain ⟨c,jc⟩ := fg.val nj
    obtain ⟨x,cx⟩ := ca.1.val (fg.typed jc).2
    have bc : sub b c := fun v vb => (((pg _ _).mp jc).2 v).mpr ⟨i,b,(sj _).mpr (.inr rfl),ib,vb⟩
    exact ⟨j,x,nj,exactSum j nj c x jc cx,h.incMono F ca add by' cx bc _ ty⟩
end ZF
end IU842
