import ICCylinders

/-! Branch-flow lemma. All levels, the body, and the bad-node predicate
are sets in the structure. Only the proof of local splitting uses fractions. -/
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m p q r s t u f g A C K U T : V}
def funded {z w : V} {h : ZF z w} (T i x : V) (p : Q h) :=
  p.n = 0 ∨ weight T i x p.n.val p.d.val
def flow (h : ZF z w) (C m T : V) :=
  coherent w C T ∧
  ∀ i x p q, N w i → e x C → weight T i x p q →
    ∃ r : Q h, p = r.n.val ∧ q = r.d.val ∧ 0 < r ∧
      (∀ a s, cyl C i x a → G m a s → r.below s) ∧
      ∀ j a b, succ i j → twoSides C i x a b →
        ∃ u v : Q h, r ≤ u + v ∧ funded T j a u ∧ funded T j b v

namespace ZF
variable (h : ZF z w)
include h

theorem payment (no : ¬ due K m T j C)
    (ax : e x C) {p : Q h} (wp : funded T j x p) (cy : cyl K j x a) (ar : G m a r) :
    permits r p := by
  rcases wp with v|v
  · exact .inl v
  · exact .inr (by by_contra bad; exact no ⟨x,_,_,a,r,ax,v,cy,ar,bad⟩)

theorem badNext (cantor : ∀ x, e x C ↔ sub x w)
    (lm : law z w (bor w C) m) (dk : bor w C K)
    (flt : flow h C m T) (ni : N w i) (ij : succ i j) (fail : due K m T i C) :
    due K m T j C := by
  obtain ⟨x,p,q,d,r,xc,wt,cd,mr,bad⟩ := fail
  obtain ⟨t,rfl,rfl,pt,_,split⟩ := flt.2 _ _ _ _ ni xc wt
  obtain ⟨a,b,sb⟩ := h.sides cantor ni x
  obtain ⟨u,v,le,ua,vb⟩ := split j a b ij sb
  have nj := h.nextMem ni ij
  obtain ⟨A,ca,da⟩ := h.cylBorel dk nj a
  obtain ⟨B,cb,db⟩ := h.cylBorel dk nj b
  obtain ⟨l,al⟩ := lm.1.val da
  obtain ⟨k,bk⟩ := lm.1.val db
  have add := sideAdd lm ij sb cd ca cb mr al bk
  by_contra no
  have ul := h.payment no sb.1 ua ca al
  have vk := h.payment no sb.2.1 vb cb bk
  have pay := h.combine (lm.1.typed al).2 (lm.1.typed bk).2 add ul vk
  exact bad ((h.permitLower add.1 pay le).resolve_left fun n => ((Q.positive _).mp pt).ne n.symm)

theorem levelPaid (cantor : ∀ x, e x C ↔ sub x w) (lm : law z w (bor w C) m)
    (flt : flow h C m T) (root : weight T z x p q) (xc : e x C)
    (ni : N w i) (lev : level C T i K) (kr : G m K r) : G r p q := by
  have : Nonempty V := ⟨z⟩
  by_contra no
  have fail := h.induct (due K m T · C) (by fm)
    ⟨x,p,q,K,r,xc,root,h.cylEmpty K x,kr,no⟩
    (fun _ _ nj jk => h.badNext cantor lm (lm.1.typed kr).1 flt nj jk)
  obtain ⟨y,a,b,u,s,yc,wt,cu,us,bad⟩ := fail i ni
  obtain ⟨v,rfl,rfl,_,pv,_⟩ := flt.2 i y a b ni yc wt
  apply bad
  apply pv u s _ us
  intro t
  rw [cu,lev]
  exact ⟨fun h' => ⟨h'.1.1,h'.2⟩,fun h' => ⟨⟨h'.1,_,_,wt.agree h'.2⟩,h'.2⟩⟩

theorem flowCompact (cantor : ∀ x, e x C ↔ sub x w) (lm : law z w (bor w C) m)
    (flt : flow h C m T) {p : Q h} (root : weight T z x p.n.val p.d.val) (xc : e x C) :
    ∃ K r, body w C T K ∧ compact w C K ∧ G m K r ∧
      ∀ q : Q h, q < p → q.below r := by
  obtain ⟨f,ff,pf⟩ := h.levels C T
  obtain ⟨K,dk,cap⟩ := h.capExists (h.borelField C) ff
  obtain ⟨r,kr⟩ := lm.1.val dk
  have bk : body w C T K := by
    intro y
    refine ⟨fun yk => ⟨dk.1 _ yk,?_⟩,?_⟩
    · intro i ni
      obtain ⟨b,ib⟩ := ff.val ni
      exact ((((pf _ _).mp ib).2 y).mp ((cap _).mp yk i b ni ib)).2
    · rintro ⟨yc,al⟩
      exact (cap _).mpr fun i b ni ib => (((pf _ _).mp ib).2 y).mpr ⟨yc,al i ni⟩
  have sh : shrinking f := by
    intro i j a b ij ia jb t tb
    obtain ⟨tc,tj⟩ := (((pf _ _).mp jb).2 t).mp tb
    exact (((pf _ _).mp ia).2 t).mpr ⟨tc,flt.1 _ _ _ (ff.typed jb).1 ij tc tj⟩
  obtain ⟨v,cv,pv⟩ := h.rationalCut p
  have vr : sub v r := by
    apply h.continuityAbove (h.borelField C) lm ff cap sh kr cv
    intro i b s ib bs
    obtain ⟨ni,lev⟩ := (pf _ _).mp ib
    have ps : p.below s := h.levelPaid cantor lm flt root xc ni lev bs
    exact h.compareCuts cv (lm.1.typed bs).2 fun q qv =>
      h.downQ (lm.1.typed bs).2 ps ((pv _).mp qv)
  exact ⟨K,r,bk,h.bodyCompact bk,kr,fun q qp => G.liftSub vr ((pv _).mpr qp)⟩
end ZF
end IU842
