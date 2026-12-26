import ICCash

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k X m p q r s t u f g A C K : V} {D : V → Prop}

def capSeq (w f a : V) := ∀ x, e x a ↔ ∀ i b, N w i → G f i b → e x b
def shrinking (f : V) := ∀ i j a b, e i j → G f i a → G f j b → sub b a
def complSeq (w X f g : V) :=
  ∀ i a b, N w i → G f i a → G g i b → difference X a b
def compMass (m X a b : V) := ∃ x, difference X a x ∧ G m x b
def upperMass (w m f s : V) :=
  ∀ i b r, N w i → G f i b → G m b r → sub r s

namespace ZF
variable (h : ZF z w)
include h

theorem complements (F : Field w X D) (ff : fn f (N w) D) :
    ∃ g, fn g (N w) D ∧ complSeq w X f g := by
  have : Nonempty V := ⟨z⟩
  let P := fun i b => ∃ a, G f i a ∧ difference X a b
  obtain ⟨g,fg,pg⟩ := h.assign w P (by fm) D (by
    intro i ni
    obtain ⟨a,ia⟩ := ff.val ni
    obtain ⟨b,_,d⟩ := F.compl a (ff.typed ia).2
    refine ⟨b,⟨a,ia,d⟩,?_⟩
    rintro c ⟨u,iu,dc⟩
    rw [ff.unique iu ia ni] at dc
    exact h.ext fun t => (dc t).trans (d t).symm) (by
    rintro i b _ ⟨a,ia,d⟩
    obtain ⟨c,dc,u⟩ := F.compl a (ff.typed ia).2
    have eq : b = c := h.ext fun t => (d t).trans (u t).symm
    exact eq.symm ▸ dc)
  refine ⟨g,fg,?_⟩
  intro i a b ni ia ib
  obtain ⟨u,iu,d⟩ := ((pg _ _).mp ib).2
  exact ff.unique iu ia ni ▸ d

theorem complementUnion (F : Field w X D) (ff : fn f (N w) D)
    (fg : fn g (N w) D) (cg : complSeq w X f g)
    (ua : unionSeq w g a) (ab : difference X a b) : capSeq w f b := by
  intro x
  rw [ab,ua]
  constructor
  · rintro ⟨xx,no⟩ i u ni iu
    obtain ⟨v,iv⟩ := fg.val ni
    by_contra nx
    exact no ⟨i,v,ni,iv,(cg i u v ni iu iv x).mpr ⟨xx,nx⟩⟩
  · intro all
    obtain ⟨u,zu⟩ := ff.val h.zero
    refine ⟨F.inside _ (ff.typed zu).2 _ (all z u h.zero zu),?_⟩
    rintro ⟨i,v,ni,iv,xv⟩
    obtain ⟨t,it⟩ := ff.val ni
    exact ((cg _ _ _ ni it iv _).mp xv).2 (all _ _ ni it)

theorem capExists (F : Field w X D) (ff : fn f (N w) D) :
    ∃ A, D A ∧ capSeq w f A := by
  obtain ⟨g,fg,cg⟩ := h.complements F ff
  obtain ⟨a,da,ua⟩ := F.unions g fg
  obtain ⟨b,db,ab⟩ := F.compl _ da
  exact ⟨b,db,h.complementUnion F ff fg cg ua ab⟩

omit h in
theorem complementAdd (F : Field w X D) (lm : law z w D m)
    (ma : G m a r) (mb : G m b s) (mx : G m X t) (ab : difference X a b) :
    plus z w r s t := by
  refine lm.2.2.1 _ _ _ _ _ _ ma mb mx (fun i ia ib => ((ab i).mp ib).2 ia) ?_
  intro i
  have p := F.inside _ (lm.1.typed ma).1 i
  rw [ab]
  tauto

theorem continuityBelow (lm : law z w D m) (ff : fn f (N w) D)
    (uf : unionSeq w f a) (gr : growing f) (ar : G m a r)
    (cy : cut z w y) (pr : plus z w y r p) (ct : cut z w t)
    (bd : ∀ i b v u, G f i b → G m b v → plus z w y v u → sub u t) :
    sub p t := by
  apply h.compareCuts pr.1 ct
  intro q qp
  obtain ⟨l,k,ly,kr,lt⟩ := h.budgetSplit cy (lm.1.typed ar).2 pr q qp
  have someStep : ∃ i b v, G f i b ∧ G m b v ∧ permits v k := by
    rcases kr with kz|⟨a,ta,o⟩
    · obtain ⟨b,zb⟩ := ff.val h.zero
      obtain ⟨v,bv⟩ := lm.1.val (ff.typed zb).2
      exact ⟨z,b,v,zb,bv,.inl kz⟩
    · obtain ⟨i,b,v,ib,bv,tv⟩ := (lm.2.2.2 _ _ _ ff uf ar gr a).mp ta
      exact ⟨i,b,v,ib,bv,.inr ⟨a,tv,o⟩⟩
  obtain ⟨i,b,v,ib,bv,kv⟩ := someStep
  obtain ⟨u,pu,_⟩ := h.plusExists cy (lm.1.typed bv).2
  exact G.liftSub (bd i b v u ib bv pu) (h.budgetBound cy (lm.1.typed bv).2 pu ly kv lt)

theorem continuityAbove (F : Field w X D) (lm : law z w D m) (ff : fn f (N w) D)
    (cap : capSeq w f A) (shr : shrinking f) (ar : G m A r)
    (cy : cut z w y) (bd : ∀ i b v, G f i b → G m b v → sub y v) : sub y r := by
  obtain ⟨g,fg,cg⟩ := h.complements F ff
  obtain ⟨a,da,ua⟩ := F.unions g fg
  obtain ⟨b,_,ab⟩ := F.compl _ da
  have cap' := h.complementUnion F ff fg cg ua ab
  have eq : b = A := h.ext fun i => (cap' i).trans (cap i).symm
  subst b
  have Aa : difference X A a := by
    intro i
    have t := F.inside _ da i
    rw [ab]
    tauto
  obtain ⟨s,as'⟩ := lm.1.val da
  obtain ⟨t,xt⟩ := lm.1.val F.full
  have cs := (lm.1.typed as').2
  obtain ⟨p,pr,_⟩ := h.plusExists cy cs
  have cr := (lm.1.typed ar).2
  have gr : growing g := by
    intro i j u v ij iu jv
    have ni := (fg.typed iu).1
    have nj := (fg.typed jv).1
    obtain ⟨k,ik⟩ := ff.val ni
    obtain ⟨l,jl⟩ := ff.val nj
    intro d du
    obtain ⟨dx,nk⟩ := (cg _ _ _ ni ik iu d).mp du
    exact (cg _ _ _ nj jl jv d).mpr ⟨dx,fun dl => nk (shr _ _ _ _ ij ik jl _ dl)⟩
  apply h.cashCancel cy cr cs pr (complementAdd F lm ar as' xt Aa)
  apply h.continuityBelow lm fg ua gr as' cy pr (lm.1.typed xt).2
  intro i u v l iu uv pl
  have ni := (fg.typed iu).1
  obtain ⟨b,ib⟩ := ff.val ni
  obtain ⟨k,bk⟩ := lm.1.val (ff.typed ib).2
  have cp := complementAdd F lm bk uv xt (cg _ _ _ ni ib iu)
  have cv := (lm.1.typed uv).2
  exact h.cutMonotone cy cv (lm.1.typed bk).2 cv pl cp (bd i b k ib bk) (.refl _)
end ZF
end IU842
