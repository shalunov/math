import ICSeriesCode
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l m f g p q u v t s r A C D H K : V}

def tailCap (w f i a : V) := ∀ x, e x a ↔ ∀ j b, N w j → sub i j → G f j b → e x b

namespace ZF
variable (h : ZF z w)
include h

theorem bracketMono (lm : law z w (bor w C) m)
    (ar : brackets m a r) (bs : brackets m b s) (ab : sub a b) : sub r s := by
  obtain ⟨c,_,cr,_,ca,_⟩ := ar
  obtain ⟨_,d,_,ds,_,bd⟩ := bs
  exact h.lawMono (h.borelField C) lm cr ds ((ca.trans ab).trans bd)

theorem bracketAdd (lm : law z w (bor w C) m)
    (ax : brackets m a x) (by' : brackets m b y) (cr : brackets m c r)
    (dj : ∀ t, e t a → ¬ e t b) (un : ∀ t, e t c ↔ e t a ∨ e t b) : plus z w x y r := by
  have F := h.borelField C
  obtain ⟨a₁,a₂,ma,na,aa,aa'⟩ := ax
  obtain ⟨b₁,b₂,mb,nb,bb,bb'⟩ := by'
  obtain ⟨c₁,c₂,mc,nc,cc,cc'⟩ := cr
  obtain ⟨d,dd,ud⟩ := h.fieldUnion F (lm.1.typed ma).1 (lm.1.typed mb).1
  obtain ⟨t,dt⟩ := lm.1.val dd
  have p := lm.2.2.1 _ _ _ _ _ _ ma mb dt (fun i ia ib => dj i (aa _ ia) (bb _ ib)) ud
  have tr := h.lawMono F lm dt nc (by
    intro i id
    exact cc' _ ((un _).mpr (((ud _).mp id).imp (aa _) (bb _))))
  obtain ⟨k,dk,kb⟩ := h.fieldDiff F (lm.1.typed nb).1 (lm.1.typed na).1
  obtain ⟨v,dv,uv⟩ := h.fieldUnion F (lm.1.typed na).1 dk
  obtain ⟨s,ks⟩ := lm.1.val dk
  obtain ⟨q,vq⟩ := lm.1.val dv
  have q' := lm.2.2.1 _ _ _ _ _ _ na ks vq (fun i ia ik => ((kb _).mp ik).2 ia) uv
  have rq := h.lawMono F lm mc vq (by
    intro i ic
    have e' := ((un _).mp (cc i ic)).imp (aa' _) (bb' _)
    rw [uv,kb]
    tauto)
  have sy := h.lawMono F lm ks nb (fun i ik => ((kb _).mp ik).1)
  have cx := (lm.1.typed ma).2
  have qt := h.cutMonotone cx (lm.1.typed ks).2 cx (lm.1.typed mb).2 q' p (.refl _) sy
  exact h.antisymm tr (rq.trans qt) ▸ p

theorem bracketComplement (lm : law z w (bor w C) m) (ax : brackets m a x)
    (by' : brackets m b y) (ab : difference C a b) (ac : sub a C)
    (ct : G m C t) : plus z w x y t :=
  h.bracketAdd lm ax by' ⟨C,C,ct,ct,.refl _,.refl _⟩ (fun i ia ib => ((ab _).mp ib).2 ia)
    (fun i => by have hi := ac i; rw [ab]; tauto)

theorem uniformHulls (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (lm : law z w (bor w C) m) (ff : fn f (N w) (allY C)) :
    ∃ g, fn g (N w) (bor w C) ∧
      ∀ i a b, G f i a → G g i b → sub a b ∧ ∀ r, brackets m a r → G m b r := by
  have F := h.borelField C
  obtain ⟨c,fc,hc⟩ := h.complements (h.fullField C) ff
  obtain ⟨d,fd,hd⟩ := h.uniformInner ad cantor lm fc
  obtain ⟨g,fg,cg⟩ := h.complements F fd
  refine ⟨g,fg,?_⟩
  intro i a b ia ib
  have ni := (ff.typed ia).1
  obtain ⟨u,iu⟩ := fc.val ni
  obtain ⟨v,iv⟩ := fd.val ni
  have au := hc _ _ _ ni ia iu
  have vb := cg _ _ _ ni iv ib
  obtain ⟨vu,s,us,vs⟩ := hd _ _ _ iu iv
  refine ⟨fun t ta => (vb _).mpr ⟨(ff.typed ia).2 _ ta,
    fun tv => ((au t).mp (vu _ tv)).2 ta⟩,?_⟩
  intro r ar
  obtain ⟨t,ct⟩ := lm.1.val F.full
  obtain ⟨l,bl⟩ := lm.1.val (fg.typed ib).2
  have cs := (lm.1.typed vs).2
  have cl := (lm.1.typed bl).2
  have cr : cut z w r := by obtain ⟨_,_,a',_⟩ := id ar; exact (lm.1.typed a').2
  have add := h.bracketComplement lm ar us au (ff.typed ia).2 ct
  have cp := h.cashComm cs cl (complementAdd F lm vs bl ct vb)
  have eq := h.antisymm (h.cashCancel cl cr cs cp add (.refl _))
    (h.cashCancel cr cl cs add cp (.refl _))
  exact eq ▸ bl

theorem tailExists {X : V} {E : V → Prop} (F : Field w X E) (ff : fn f (N w) E)
    (ni : N w i) : ∃ a, E a ∧ tailCap w f i a := by
  have : Nonempty V := ⟨z⟩
  let P := fun j a => (sub i j ∧ G f j a) ∨ (¬sub i j ∧ G f i a)
  obtain ⟨g,fg,pg⟩ := h.assign w P (by fm) E (by
    intro j nj
    by_cases ij : sub i j
    · simpa only [P,ij,true_and,not_true,false_and,or_false] using ff.2 _ nj
    · simpa only [P,ij,false_and,not_false_eq_true,true_and,false_or] using ff.2 _ ni)
    (by rintro _ _ _ (⟨_,v⟩|⟨_,v⟩) <;> exact (ff.typed v).2)
  obtain ⟨a,da,ca⟩ := h.capExists F fg
  refine ⟨a,da,?_⟩
  intro t
  rw [ca]
  constructor
  · exact fun all j b nj ij jb => all j b nj ((pg _ _).mpr ⟨nj,.inl ⟨ij,jb⟩⟩)
  · intro all j b nj jb
    rcases ((pg _ _).mp jb).2 with ⟨ij,r⟩ | ⟨_,r⟩
    · exact all j b nj ij r
    · exact all i b ni (.refl _) r

theorem tailGraph {X : V} {E : V → Prop} (F : Field w X E) (ff : fn f (N w) E) :
    ∃ g, fn g (N w) E ∧ ∀ i a, G g i a ↔ N w i ∧ tailCap w f i a := by
  have : Nonempty V := ⟨z⟩
  refine h.assign w (tailCap w f) (by fm) E ?_ ?_
  · intro i ni
    obtain ⟨a,_,ta⟩ := h.tailExists F ff ni
    exact ⟨a,ta,fun _ t => h.ext fun x => (t x).trans (ta x).symm⟩
  · intro i b ni tb
    obtain ⟨a,da,ta⟩ := h.tailExists F ff ni
    have eq : a = b := h.ext fun x => (ta x).trans (tb x).symm
    exact eq ▸ da
end ZF
end IU842
