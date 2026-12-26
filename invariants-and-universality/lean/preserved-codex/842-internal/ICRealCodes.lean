import ICCountable

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {C X Y K U i j n p t r f g T : V} {D : V → Prop}

def tree (w p : V) := ∃ n a, N w n ∧ sub a n ∧ op n a p
def hit (w K p : V) := ∃ n a x, N w n ∧ sub a n ∧ op n a p ∧ e x K ∧ agrees n a x
def coded (C : V) (D : V → Prop) := ∃ g, inj g D (members C)

namespace ZF
variable (h : ZF z w)
include h

theorem compactSet (C : V) : named (compact w C) := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨p,hp⟩ := h.pow C
  obtain ⟨s,hs⟩ := h.sep p (compact w C) (by fm)
  exact ⟨s,fun a => (hs _).trans (and_iff_right_of_imp fun t => (hp _).mpr t.1)⟩

theorem trace (x n : V) : ∃ a, sub a n ∧ agrees n a x := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨a,ha⟩ := h.sep n (fun t => e t x) (by fm)
  exact ⟨a,fun t ta => ((ha _).mp ta).1,fun i hi => (ha i).trans (and_iff_right hi)⟩

theorem hitSubset (ka : compact w C a) (kb : compact w C b)
    (imp : ∀ p, hit w a p → hit w b p) : sub a b := by
  intro x xa
  by_contra xb
  obtain ⟨_,v,ov,pv⟩ := id kb
  obtain ⟨n,nn,hx⟩ := ov.2 x ((pv _).mpr ⟨ka.1 _ xa,xb⟩)
  obtain ⟨u,un,au⟩ := h.trace x n
  obtain ⟨p,o⟩ := h.opExists n u
  obtain ⟨m,t,y,_,_,o',yb,ty'⟩ := imp p ⟨n,u,x,nn,un,o,xa,au⟩
  rw [(opUnique o' o).1,(opUnique o' o).2] at ty'
  have yc := ((pv _).mp (hx y (kb.1 _ yb) (au.symm.trans ty'))).2
  exact yc yb

theorem compactCoded (cantor : ∀ x, e x C ↔ sub x w) : coded C (compact w C) := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨g,ig⟩ := h.countableTree
  let E := fun K j => ∃ p, G g p j ∧ hit w K p
  let P := fun K A => ∀ j, e j A ↔ N w j ∧ E K j
  obtain ⟨f,ff,pf⟩ := h.assignOn (h.compactSet C) P (by fm) (members C) (by
    intro K _
    obtain ⟨a,ha⟩ := h.sep w (E K) (by fm)
    exact ⟨a,ha,fun _ hb => h.ext fun t => (hb t).trans (ha t).symm⟩)
    (fun _ a _ p => (cantor a).mpr fun _ u => ((p _).mp u).1)
  have recover {K A : V} (ka : G f K A) {p j : V} (pj : G g p j) :
      e j A ↔ hit w K p := by
    rw [((pf _ _).mp ka).2 j]
    refine ⟨?_,fun a => ⟨(ig.1.typed pj).2,p,pj,a⟩⟩
    rintro ⟨_,u,uj,hu⟩
    exact ig.2 _ _ _ uj pj ▸ hu
  have inc {a b c : V} (ac : G f a c) (bc : G f b c) : sub a b := by
    apply h.hitSubset (ff.typed ac).1 (ff.typed bc).1
    intro p hp
    obtain ⟨n,u,_,nn,un,o,_⟩ := id hp
    obtain ⟨j,pj⟩ := ig.1.val (x := p) ⟨n,u,nn,un,o⟩
    exact (recover bc pj).mp ((recover ac pj).mpr hp)
  exact ⟨f,ff,fun _ _ _ ac bc => h.antisymm (inc ac bc) (inc bc ac)⟩

theorem choiceCoded (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (code : coded C D) (T : V) (total : ∀ i, N w i → ∃ x, D x ∧ G T i x) :
    ∃ f, fn f (N w) D ∧ ∀ i x, G f i x → G T i x := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨g,ig⟩ := code
  obtain ⟨A,_,pA⟩ := h.relSet w C (fun i c => ∃ x, G T i x ∧ G g x c) (by fm)
  obtain ⟨s,fs,ps⟩ := h.choiceReal ad cantor A (by
    intro i ni
    obtain ⟨x,dx,ix⟩ := total _ ni
    obtain ⟨c,xc⟩ := ig.1.val dx
    have cc := (ig.1.typed xc).2
    exact ⟨c,cc,(pA _ _).mpr ⟨ni,cc,x,ix,xc⟩⟩)
  obtain ⟨f,ff,pf⟩ := h.assign w (fun i x => G T i x ∧ ∃ c, G s i c ∧ G g x c)
    (by fm) D (by
      intro i ni
      obtain ⟨c,ic⟩ := fs.val ni
      obtain ⟨x,ix,xc⟩ := ((pA _ _).mp (ps _ _ ic)).2.2
      refine ⟨x,⟨ix,c,ic,xc⟩,?_⟩
      rintro y ⟨_,d,id',yd⟩
      exact ig.2 _ _ _ (fs.unique id' ic ni ▸ yd) xc)
    (fun _ _ _ ⟨_,_,_,xc⟩ => (ig.1.typed xc).1)
  exact ⟨f,ff,fun _ _ t => ((pf _ _).mp t).2.1⟩

theorem choiceCompact (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (T : V) (total : ∀ i, N w i → ∃ k, compact w C k ∧ G T i k) :
    ∃ f, fn f (N w) (compact w C) ∧ ∀ i k, G f i k → G T i k :=
  h.choiceCoded ad cantor (h.compactCoded cantor) T total
end ZF
end IU842
