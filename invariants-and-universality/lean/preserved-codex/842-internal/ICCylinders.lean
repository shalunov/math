import ICContinuity

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k X m p q r s t u f g A C K U T : V}

def cyl (X i x a : V) := ∀ t, e t a ↔ e t X ∧ agrees i x t
def child (i x y : V) := agrees i x y
def twoSides (C i x a b : V) := e a C ∧ e b C ∧
  agrees i x a ∧ agrees i x b ∧ ¬ e i a ∧ e i b
def weight (T i x p q : V) :=
  ∃ a b c, sub a i ∧ agrees i a x ∧ op i a b ∧ op p q c ∧ G T b c
def live (T i x : V) := ∃ p q, weight T i x p q
def level (C T i K : V) := ∀ x, e x K ↔ e x C ∧ live T i x
def body (w C T K : V) := ∀ x, e x K ↔ e x C ∧ ∀ i, N w i → live T i x
def coherent (w C T : V) :=
  ∀ i j x, N w j → e i j → e x C → live T j x → live T i x
def due (K m T i C : V) :=
  ∃ x p q a r, e x C ∧ weight T i x p q ∧ cyl K i x a ∧ G m a r ∧ ¬G r p q

theorem weight.agree (a : weight T i x p q) (b : agrees i x y) : weight T i y p q := by
  obtain ⟨u,v,r,ui,ux,o,t,n⟩ := a
  exact ⟨u,v,r,ui,ux.trans b,o,t,n⟩

theorem live.agree (u : live T i x) (v : agrees i x y) : live T i y :=
  let ⟨p,q,r⟩ := u; ⟨p,q,r.agree v⟩

namespace ZF
variable (h : ZF z w)
include h

theorem cylExists (X i x : V) : ∃ a, cyl X i x a := by
  have : Nonempty V := ⟨z⟩
  exact h.sep X (fun t => agrees i x t) (by fm)

theorem cylUnique (m : cyl X i x a) (n : cyl X i x b) : a = b :=
  h.ext fun t => (m t).trans (n t).symm

theorem cylEmpty (X x : V) : cyl X z x X := by
  exact fun _ => ⟨fun h' => ⟨h',fun _ t => (h.empty _ t).elim⟩,And.left⟩

theorem clopenCyl (x : V) (ni : N w i) (C : V) :
    ∃ a, cyl C i x a ∧ opens w C a ∧ compact w C a := by
  obtain ⟨a,ca⟩ := h.cylExists C i x
  obtain ⟨b,hb⟩ := h.awayExists C x i
  have ac : sub a C := fun _ ta => ((ca _).mp ta).1
  refine ⟨a,ca,⟨ac,?_⟩,ac,b,⟨fun _ t => ((hb _).mp t).1,?_⟩,?_⟩
  · intro t ta
    exact ⟨i,ni,fun y yc ty' => (ca _).mpr ⟨yc,((ca _).mp ta).2.trans ty'⟩⟩
  · intro t tb
    exact ⟨i,ni,fun y yc (ty' : agrees i t y) =>
      (hb _).mpr ⟨yc,fun xy => ((hb _).mp tb).2 (xy.trans ty'.symm)⟩⟩
  · intro t; rw [hb,ca]; tauto

theorem intersectBorel (da : bor w C a) (db : bor w C b) :
    ∃ k, bor w C k ∧ ∀ x, e x k ↔ e x a ∧ e x b := by
  obtain ⟨u,du,ub⟩ := (h.borelField C).compl b db
  obtain ⟨k,dk,ka⟩ := h.fieldDiff (h.borelField C) da du
  refine ⟨k,dk,fun t => ?_⟩
  have inc := da.1 t
  rw [ka,ub]; tauto

theorem cylBorel (dk : bor w C K) (ni : N w i) (x : V) :
    ∃ a, cyl K i x a ∧ bor w C a := by
  obtain ⟨b,cb,_,kb⟩ := h.clopenCyl x ni C
  obtain ⟨a,da,ab⟩ := h.intersectBorel dk (h.compactBorel kb)
  refine ⟨a,?_,da⟩
  intro t
  have inc := dk.1 t
  rw [ab,cb]; tauto

theorem sides (cantor : ∀ x, e x C ↔ sub x w) (ni : N w i) (x : V) :
    ∃ a b, twoSides C i x a b := by
  obtain ⟨a,ai,ax⟩ := h.trace x i
  obtain ⟨p,hp⟩ := h.pair i i
  obtain ⟨b,hb⟩ := h.union a p
  have aw := ai.trans (h.natSub ni)
  have bw : sub b w := by
    intro t tb
    rcases (hb _).mp tb with ta|tp
    · exact aw _ ta
    · exact ((hp t).mp tp).elim (fun e => e.symm ▸ ni) (fun e => e.symm ▸ ni)
  refine ⟨a,b,(cantor _).mpr aw,(cantor _).mpr bw,ax.symm,?_,
    fun ia => h.irreflexive i (ai _ ia),(hb _).mpr (.inr ((hp _).mpr (.inl rfl)))⟩
  intro t ti
  have ne : t ≠ i := fun e => h.irreflexive i (e ▸ ti)
  rw [hb,hp,ax _ ti]; simp [ne]

omit h in
theorem sideAdd (lm : law z w (bor w C) m) (ij : succ i j)
    (sb : twoSides C i x a b) (root : cyl K i x t) (left : cyl K j a u) (right : cyl K j b c)
    (mr : G m t r) (ml : G m u p) (mq : G m c q) : plus z w p q r := by
  obtain ⟨_,_,xa,xb,na,ib⟩ := sb
  refine lm.2.2.1 _ _ _ _ _ _ ml mq mr ?_ ?_
  · intro v vu vc
    have ab := ((left _).mp vu).2.trans ((right _).mp vc).2.symm
    exact na ((ab _ ((ij _).mpr (.inr rfl))).mpr ib)
  · intro v
    rw [root,left,right]
    constructor
    · rintro ⟨vk,xv⟩
      by_cases iv : e i v
      · refine .inr ⟨vk,?_⟩
        intro n nj
        exact ((ij _).mp nj).elim (xb.symm.trans xv n)
          (fun eq => eq.symm ▸ iff_of_true ib iv)
      · refine .inl ⟨vk,?_⟩
        intro n nj
        exact ((ij _).mp nj).elim (xa.symm.trans xv n)
          (fun eq => eq.symm ▸ iff_of_false na iv)
    · have ss : sub i j := fun _ ni => (ij _).mpr (.inl ni)
      rintro (⟨vk,av⟩|⟨vk,bv⟩)
      · exact ⟨vk,xa.trans (av.restrict ss)⟩
      · exact ⟨vk,xb.trans (bv.restrict ss)⟩

omit h in
theorem levelBorel (ni : N w i) (lev : level C T i K) : bor w C K := by
  have op : opens w C K := ⟨fun _ t => ((lev _).mp t).1,fun t tk =>
    ⟨i,ni,fun y yc v => (lev _).mpr ⟨yc,((lev _).mp tk).2.agree v⟩⟩⟩
  exact ⟨op.1,fun _ s => s.2.1 _ op⟩

theorem levels (C T : V) : ∃ f, fn f (N w) (bor w C) ∧
    ∀ i K, G f i K ↔ N w i ∧ level C T i K := by
  have : Nonempty V := ⟨z⟩
  exact h.assign w (level C T) (by fm) (bor w C) (by
    intro i _
    obtain ⟨a,ha⟩ := h.sep C (live T i) (by fm)
    exact ⟨a,ha,fun _ h' => h.ext fun v => (h' v).trans (ha v).symm⟩)
    (fun _ _ ni l => levelBorel ni l)

theorem bodyCompact (b : body w C T K) : compact w C K := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨a,ha⟩ := h.sep C (fun x => ¬e x K) (by fm)
  refine ⟨fun _ t => ((b _).mp t).1,a,⟨fun _ t => ((ha _).mp t).1,?_⟩,ha⟩
  intro x xa
  obtain ⟨xc,nk⟩ := (ha _).mp xa
  have fail : ¬∀ i, N w i → live T i x := fun l => nk ((b _).mpr ⟨xc,l⟩)
  simp only [not_forall] at fail
  obtain ⟨i,ni,no⟩ := fail
  exact ⟨i,ni,fun y yc (p : agrees i x y) =>
    (ha _).mpr ⟨yc,fun yk => no ((((b _).mp yk).2 i ni).agree p.symm)⟩⟩
end ZF
end IU842
