import ICLaws

/-! Countable additivity stated by internal series of nonnegative cuts. -/
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {X m i j k f g s u v r : V} {D : V → Prop}

def prefixUnion (f n a : V) := ∀ t, e t a ↔ ∃ i b, e i n ∧ G f i b ∧ e t b
def disjointSeq (f : V) :=
  ∀ i j a b, G f i a → G f j b → i ≠ j → ∀ t, e t a → ¬e t b
def growing (f : V) := ∀ i j a b, e i j → G f i a → G f j b → sub a b
def partialSums (z w m f s : V) := fn s (N w) (cut z w) ∧ G s z z ∧
  ∀ i j a x y r, succ i j → G f i a → G m a x → G s i y → G s j r → plus z w y x r
def countablyAdditive (z w : V) (D : V → Prop) (m : V) :=
  fn m D (cut z w) ∧ G m z z ∧
  ∀ f a r, fn f (N w) D → disjointSeq f → unionSeq w f a → G m a r →
    ∃ s, partialSums z w m f s ∧ unionSeq w s r

namespace ZF
variable (h : ZF z w)
include h

theorem assign (a : V) (P : V → V → Prop) (d : D₂ P) (B : V → Prop)
    (u : ∀ i, e i a → ∃! y, P i y)
    (valid : ∀ i y, e i a → P i y → B y) :
    ∃ g, fn g (fun i => e i a) B ∧ ∀ i y, G g i y ↔ e i a ∧ P i y := by
  obtain ⟨b,hb⟩ := h.repl a P d u
  obtain ⟨g,fg,hg⟩ := h.graph a b P d (by
    intro i hi
    obtain ⟨y,py,uy⟩ := u i hi
    exact ⟨y,⟨(hb y).mpr ⟨i,hi,py⟩,py⟩,fun t ht => uy t ht.2⟩)
  refine ⟨g,fg.toRange (fun y hy => ?_),fun i y => (hg _ _).trans ?_⟩
  · obtain ⟨i,hi,py⟩ := (hb y).mp hy
    exact valid i _ hi py
  · exact ⟨fun r => ⟨r.1,r.2.2⟩,fun r => ⟨r.1,(hb y).mpr ⟨i,r⟩,r.2⟩⟩

theorem cutExt (hx : cut z w x) (hy : cut z w y)
    (eq : ∀ a b, rat z w a b → (G x a b ↔ G y a b)) : x = y :=
  h.antisymm (h.relSub hx.1 fun _ _ p =>
    (eq _ _ ⟨(hx.1.typed p).1,(hx.1.typed p).2⟩).mp p)
    (h.relSub hy.1 fun _ _ p =>
    (eq _ _ ⟨(hy.1.typed p).1,(hy.1.typed p).2⟩).mpr p)

theorem plusUnique (p : plus z w x y a) (q : plus z w x y b) : a = b :=
  h.cutExt p.1 q.1 fun i j u => (p.2 i j u).trans (q.2 i j u).symm

theorem noEmptyEntry (a b : V) : ¬G z a b := fun ⟨t,p,_⟩ => h.empty t p

theorem zeroLeft (p : plus z w z x y) (q : cut z w x) : y = x := by
  exact h.cutExt p.1 q fun i j r =>
    (p.2 i j r).trans ⟨fun u => (u.resolve_left (h.noEmptyEntry i j)).resolve_right
      (fun ⟨i,_,k,s,_⟩ => h.noEmptyEntry i k s),fun v => .inr (.inl v)⟩

theorem zeroRight (p : plus z w x z y) (q : cut z w x) : y = x := by
  exact h.cutExt p.1 q fun i j r =>
    (p.2 i j r).trans ⟨fun u => u.resolve_right (fun v => v.elim (h.noEmptyEntry i j)
      (fun ⟨_,j,k,_,s,_⟩ => h.noEmptyEntry j k s)),Or.inl⟩

theorem prefixUnique (p : prefixUnion f i a) (q : prefixUnion f i b) : a = b :=
  h.ext fun t => (p t).trans (q t).symm

theorem prefixZero (f : V) : prefixUnion f z z := by
  intro t
  exact iff_of_false (h.empty t) (fun ⟨j,_,jz,_⟩ => h.empty j jz)

omit h in
theorem prefixNext (ff : fn f (N w) D) (si : succ i j) (p : prefixUnion f i a)
    (q : G f i b) (o : ∀ t, e t c ↔ e t a ∨ e t b) : prefixUnion f j c := by
  intro t
  rw [o,p]
  constructor
  · rintro (⟨k,u,ki,ku,tu⟩|tb)
    · exact ⟨k,u,(si k).mpr (.inl ki),ku,tu⟩
    · exact ⟨i,b,(si i).mpr (.inr rfl),q,tb⟩
  · rintro ⟨k,u,kj,ku,tu⟩
    rcases (si k).mp kj with ki|rfl
    · exact .inl ⟨k,u,ki,ku,tu⟩
    · exact .inr (ff.unique ku q (ff.typed ku).1 ▸ tu)

theorem prefixes (F : Field w X D) (mf : fn m D (cut z w)) (mz : G m z z)
    (ff : fn f (N w) D) :
    ∃ g, fn g (N w) D ∧ ∀ i a, G g i a ↔ N w i ∧ prefixUnion f i a := by
  have : Nonempty V := ⟨z⟩
  let P := fun i => ∃ a r, prefixUnion f i a ∧ G m a r
  have mac := h.induct P (by fm) ⟨z,z,h.prefixZero f,mz⟩ (by
    rintro i j ni sij ⟨a,x,p,ax⟩
    obtain ⟨b,ib⟩ := ff.val ni
    obtain ⟨c,dc,uc⟩ := h.fieldUnion F (mf.typed ax).1 (ff.typed ib).2
    obtain ⟨y,cy⟩ := mf.val dc
    exact ⟨c,y,prefixNext ff sij p ib uc,cy⟩)
  apply h.assign w (prefixUnion f) (by fm) D
  · intro i ni
    obtain ⟨a,_,p,_⟩ := mac i ni
    exact ⟨a,p,fun _ q => h.prefixUnique q p⟩
  · intro i a ni p
    obtain ⟨b,_,q,mb⟩ := mac i ni
    exact h.prefixUnique q p ▸ (mf.typed mb).1

theorem countablyAdditive_of_law (F : Field w X D) (l : law z w D m) :
    countablyAdditive z w D m := by
  have : Nonempty V := ⟨z⟩
  refine ⟨l.1,l.2.1,?_⟩
  intro f a r ff disj un ma
  obtain ⟨g,fg,pg⟩ := h.prefixes F l.1 l.2.1 ff
  obtain ⟨s,fs,ps⟩ := h.assign w (fun i y => ∃ b, G g i b ∧ G m b y) (by fm)
    (cut z w) (by
      intro i ni
      obtain ⟨b,ib⟩ := fg.val ni
      obtain ⟨x,bx⟩ := l.1.val (fg.typed ib).2
      refine ⟨x,⟨b,ib,bx⟩,?_⟩
      rintro y ⟨c,ic,cy⟩
      rw [fg.unique ic ib ni] at cy
      exact l.1.unique cy bx (fg.typed ib).2)
    (fun _ _ _ ⟨_,_,mb⟩ => (l.1.typed mb).2)
  refine ⟨s,⟨fs,(ps _ _).mpr ⟨h.zero,z,(pg _ _).mpr ⟨h.zero,h.prefixZero f⟩,l.2.1⟩,?_⟩,?_⟩
  · intro i j b x y t ij ib bx iy jt
    obtain ⟨ni,c,ic,cy⟩ := (ps _ _).mp iy
    obtain ⟨_,d,jd,dt⟩ := (ps _ _).mp jt
    have pc := ((pg _ _).mp ic).2
    have pd := ((pg _ _).mp jd).2
    apply l.2.2.1 c b d y x t cy bx dt
    · intro u uc ub
      obtain ⟨k,v,ki,kv,uv⟩ := (pc u).mp uc
      exact disj k i v b kv ib (fun e => h.irreflexive i (e ▸ ki)) u uv ub
    · obtain ⟨d',o⟩ := h.union c b
      exact h.prefixUnique (prefixNext ff ij pc ib o) pd ▸ o
  · have ug : unionSeq w g a := by
      intro t
      rw [un]
      constructor
      · rintro ⟨i,b,ni,ib,tb⟩
        obtain ⟨j,nj,sj⟩ := h.next ni
        obtain ⟨d,jd⟩ := fg.val nj
        exact ⟨j,d,nj,jd,(((pg _ _).mp jd).2 t).mpr ⟨i,b,(sj _).mpr (.inr rfl),ib,tb⟩⟩
      · rintro ⟨i,b,ni,ib,tb⟩
        obtain ⟨k,c,ki,kc,tc⟩ := (((pg _ _).mp ib).2 t).mp tb
        exact ⟨k,c,h.natSub ni _ ki,kc,tc⟩
    have gr : growing g := by
      intro i j b c ij ib jc t tb
      obtain ⟨k,d,ki,kd,td⟩ := (((pg _ _).mp ib).2 t).mp tb
      exact (((pg _ _).mp jc).2 t).mpr
        ⟨k,d,h.transNat (fg.typed jc).1 i ij k ki,kd,td⟩
    intro t
    rw [l.2.2.2 g a r fg ug ma gr]
    exact ⟨fun ⟨i,b,y,ib,by',ty⟩ =>
      ⟨i,y,(fg.typed ib).1,(ps _ _).mpr ⟨(fg.typed ib).1,b,ib,by'⟩,ty⟩,
      fun ⟨i,y,_,iy,ty⟩ => by
        obtain ⟨_,b,ib,by'⟩ := (ps _ _).mp iy
        exact ⟨i,b,y,ib,by',ty⟩⟩
end ZF
end IU842
