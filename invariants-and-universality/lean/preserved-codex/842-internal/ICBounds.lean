import ICMass
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A C X Y L : V}
noncomputable section
namespace NN
variable {h : ZF z w}
def unitFee (i : NN h) : Q h :=
  ⟨1,i.next,lt_of_le_of_lt (nonneg _) (nextGt i)⟩
def fee (i : NN h) : Mass h := Mass.real i.unitFee

theorem feeLt {i j : NN h} (lt : i < j) : j.fee < i.fee := by
  apply Mass.realLt
  change 1 * i.next < 1 * j.next
  rw [one_mul,one_mul]
  exact lt_of_le_of_lt (nextLe lt) (nextGt j)

theorem feeBelow {p : Q h} (pos : 0 < p) : p.d.fee < Mass.real p := by
  apply Mass.realLt
  change 1 * p.d < p.n * p.d.next
  have o : (1 : NN h) ≤ p.n := nextLe ((Q.positive p).mp pos)
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (nextGt _) zero_lt_one)
    (mul_le_mul_of_nonneg_right o (nonneg _))

theorem squeeze {a b : Mass h} (v : ∀ i : NN h, a ≤ b + i.fee) : a ≤ b := by
  by_contra no
  obtain ⟨p,pos,le⟩ := Mass.gap (lt_of_not_ge no)
  exact (add_lt_add_right (feeBelow pos) b).not_ge (le.trans (v _))
end NN

def feeCode (z w i u : V) := ∃ j t, succ i j ∧ succ z t ∧
  cut z w u ∧ ∀ a b, rat z w a b → (G u a b ↔ ratioLt w a b t j)

namespace ZF
variable (h : ZF z w)
include h

theorem feeIff (i : NN h) : feeCode z w i.val x ↔ x = i.fee.val := by
  have eq (a b : V) (ab : rat z w a b) :
      G i.fee.val a b ↔ ratioLt w a b (1 : NN h).val i.next.val :=
    (Mass.rational (Q.ofRat h ab) i.unitFee).trans
      (NN.ratio (i := (Q.ofRat h ab).n) (j := (Q.ofRat h ab).d)
        (k := (1 : NN h)) (l := i.next)).symm
  constructor
  · rintro ⟨j,t,sj,st,cx,f⟩
    rw [h.uniqueSucc sj i.step,h.uniqueSucc st (NN.step (0 : NN h))] at f
    exact h.cutExt cx i.fee.ok fun a b ab => (f a b ab).trans (eq _ _ ab).symm
  · rintro rfl
    exact ⟨i.next.val,(1 : NN h).val,i.step,NN.step 0,i.fee.ok,eq⟩

theorem feeSeries : ∃ f, fn f (N w) (cut z w) ∧ ∀ i : NN h, G f i.val i.fee.val := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨f,ff,pf⟩ := h.assign w (feeCode z w) (by fm) (cut z w) (by
    intro i ni
    let a : NN h := ⟨i,ni⟩
    exact ⟨_,(h.feeIff a).mpr rfl,fun _ t => (h.feeIff a).mp t⟩)
    (fun _ _ _ ⟨_,_,_,_,cx,_⟩ => cx)
  exact ⟨f,ff,fun i => (pf _ _).mpr ⟨i.nat,(h.feeIff i).mpr rfl⟩⟩

theorem supMass (L : V) (bound : Mass h)
    (ok : ∀ t, e t L → cut z w t ∧ sub t bound.val) :
    ∃ m : Mass h, ∀ a, e a m.val ↔ ∃ t, e t L ∧ e a t := by
  obtain ⟨b,ub⟩ := h.sUnion L
  have subb : sub b bound.val := by
    intro t tb
    obtain ⟨x,xl,tx⟩ := (ub _).mp tb
    exact (ok _ xl).2 _ tx
  have un (i j : V) : G b i j ↔ ∃ x, e x L ∧ G x i j := by
    constructor
    · rintro ⟨p,pb,o⟩
      obtain ⟨x,xl,px⟩ := (ub _).mp pb
      exact ⟨x,xl,p,px,o⟩
    · rintro ⟨x,xl,p,px,o⟩
      exact ⟨p,(ub _).mpr ⟨x,xl,px⟩,o⟩
  have cb : cut z w b := by
    obtain ⟨i,j,ij,no⟩ := bound.ok.2.1
    refine h.cut_iff_rounded.mpr ⟨fun _ t => bound.ok.1 _ (subb _ t),
      ⟨i,j,ij,fun v => no (v.liftSub subb)⟩,?_,?_⟩
    · intro a c d f ac df lt
      obtain ⟨x,xl,dx⟩ := (un _ _).mp df
      exact (un _ _).mpr ⟨x,xl,(h.cut_iff_rounded.mp (ok _ xl).1).2.2.1 _ _ _ _ ac dx lt⟩
    · intro i j ij
      obtain ⟨x,xl,ix⟩ := (un _ _).mp ij
      obtain ⟨a,c,ax,lt⟩ := (h.cut_iff_rounded.mp (ok _ xl).1).2.2.2 _ _ ix
      exact ⟨a,c,(un _ _).mpr ⟨x,xl,ax⟩,lt⟩
  exact ⟨⟨b,cb⟩,ub⟩

theorem nearSup (b : Mass h) (ub : ∀ a, e a b.val ↔ ∃ t, e t L ∧ e a t)
    (ok : ∀ t, e t L → cut z w t) (ne : ∃ t, e t L)
    {x y : Mass h} (lt : x < y) : ∃ t : Mass h, e t.val L ∧ b+x ≤ t+y := by
  by_contra no
  have gap : b+y ≤ b+x := by
    apply h.compareCuts (b+y).ok (b+x).ok
    intro p py
    obtain ⟨u,v,ub',vy,lt'⟩ := h.budgetSplit b.ok y.ok (Mass.sum _ _) p py
    have ex : ∃ t : Mass h, e t.val L ∧ permits t.val u := by
      rcases ub' with nu|⟨a,ab,o⟩
      · obtain ⟨t,tl⟩ := ne
        exact ⟨⟨t,ok _ tl⟩,tl,.inl nu⟩
      · obtain ⟨t,tl,at'⟩ := (ub a).mp ab
        exact ⟨⟨t,ok _ tl⟩,tl,.inr ⟨a,at',o⟩⟩
    obtain ⟨t,tl,ut⟩ := ex
    have le : t+y ≤ b+x := le_of_not_gt (fun l => no ⟨t,tl,l.le⟩)
    exact G.liftSub le (h.budgetBound t.ok y.ok (Mass.sum _ _) ut vy lt')
  exact (add_lt_add_right lt b).not_ge gap

theorem belowLimit (lm : law z w (allY X) m) (ff : fn f (N w) (allY X))
    (uf : unionSeq w f a) (gr : growing f) (ax : sub a X)
    {p q : Mass h} (le : ∀ i b, G f i b → p + mass h m b ≤ q) :
    p + mass h m a ≤ q := by
  apply h.continuityBelow lm ff uf gr (h.atMass lm ax) p.ok (Mass.sum _ _) q.ok
  intro i b v u ib bv pu
  rw [← h.valMass lm bv] at pu
  rw [h.plusUnique pu (Mass.sum p (mass h m b))]
  exact le _ _ ib
end ZF
end
end IU842
