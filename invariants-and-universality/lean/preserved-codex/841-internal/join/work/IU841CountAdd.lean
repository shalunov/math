import IU841Truncated
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}


open IU842 (mass cyl)
variable {P p t A B D U H J : M}
variable {h : d.Inputs K}
variable {z : d.ZF} {u v w r' : NatI z → Money z} {F G H' : M}


def FitsIn (z : d.ZF) (F G : M) (n : NatI z) :=
  ∀ (x : M) (a b : NatI z), ap F x a.val → ap G x b.val → a+b ≤ n

theorem capStep (z : d.ZF) (ff : fn (el X) d.N F) (fg : fn (el X) d.N G)
    (n i : NatI z) (bd : FitsIn z F G n)
    (a : CapAdd d X F G i.val A) (b : CapAdd d X F G i.next.val B)
    (e : Above X G i.val U) :
    Bump X U A B ∧ (∀ x y, E x U → ap A x y → E y n.val) := by
  have fa := fn842.mp a.1
  have fb := fn842.mp b.1
  constructor
  · intro x u v xu xv
    have xx := (apTyped fa.1 xu).1
    obtain ⟨r,⟨nr,xr⟩,_⟩ := ff.2 _ xx
    obtain ⟨s,⟨ns,xs⟩,_⟩ := fg.2 _ xx
    let k : NatI z := ⟨r,nr⟩
    let l : NatI z := ⟨s,ns⟩
    rw [apUnique fa xu (cappedAt z ff i a (a := k) (b := l) xr xs),
      apUnique fb xv (cappedAt z ff i.next b (a := k) (b := l) xr xs)]
    refine ⟨fun t => ?_,fun t => ?_,xx⟩
    · have il : i < l := (aboveRead fg e xs).mp t
      rw [min_eq_right il.le,min_eq_right (NN.nextLe il),NN.addNext]
      exact (k+i).step
    · have li : l ≤ i := le_of_not_gt (fun il => t ((aboveRead fg e xs).mpr il))
      rw [min_eq_left li,min_eq_left (li.trans (NN.nextGt _).le)]
  · intro x y xu xy
    have xx := (apTyped fa.1 xy).1
    obtain ⟨r,⟨nr,xr⟩,_⟩ := ff.2 _ xx
    obtain ⟨s,⟨ns,xs⟩,_⟩ := fg.2 _ xx
    let k : NatI z := ⟨r,nr⟩
    let l : NatI z := ⟨s,ns⟩
    have il : i < l := (aboveRead fg e xs).mp xu
    rw [apUnique fa xy (cappedAt z ff i a (a := k) (b := l) xr xs),min_eq_right il.le]
    exact lt_of_lt_of_le (NN.addStrict il k) (bd _ k l xr xs)

theorem countsAdd {y' z' : NatI z → Money z}
    (lm : IU842.law d.z d.w (allY X) m) (ff : fn (el X) d.N F)
    (fg : fn (el X) d.N G) (fh : fn (el X) d.N H) (n : NatI z) (bd : FitsIn z F G n)
    (add : ∀ (x : M) (a b : NatI z), ap F x a.val → ap G x b.val → ap H x (a+b).val)
    (a : Counts z X m F u v) (b : Counts z X m G w r') (c : Counts z X m H y' z') :
    v n + r' n = z' n := by
  obtain ⟨r,tr,er⟩ := traceCost z lm ff fg n
  have start' : CapAdd d X F G d.z F := by
    refine ⟨fn842.mpr ff,?_⟩
    intro x p q y xp _ xy
    rw [apUnique ff xy xp]
    exact .inl ⟨fun _ e => ((zf842 z).empty _ e).elim,(zf842 z).sumZero (apTyped ff.1 xp).2⟩
  have end' : CapAdd d X F G n.val H := by
    refine ⟨fn842.mpr fh,?_⟩
    intro x p q y xp xq xy
    let i : NatI z := ⟨p,(apTyped ff.1 xp).2⟩
    let j : NatI z := ⟨q,(apTyped fg.1 xq).2⟩
    rw [apUnique fh xy (add x i j xp xq)]
    rcases lt_or_eq_of_le ((le_add_of_nonneg_left (NN.nonneg i)).trans
      (bd _ i j xp xq)) with lt|eq
    · exact .inr ⟨lt,NN.add i j⟩
    · exact .inl ⟨eq.ge,by rw [← eq]; exact NN.add i j⟩
  rw [← er _ H end' _ _ c]
  apply trackEq z (trackedAdd z (trackedConst z (v n)) b.sum.tr) tr n
  · rw [b.sum.zero,add_zero,er 0 F start' _ _ a]
  intro i _ ih
  obtain ⟨A,ca,_⟩ := capExists z ff fg i
  obtain ⟨B,cb,_⟩ := capExists z ff fg i.next
  obtain ⟨u1,v1,c1⟩ := countsExist z lm A
  obtain ⟨u2,v2,c2⟩ := countsExist z lm B
  obtain ⟨T,ht⟩ := aboveExists z X G i.val
  obtain ⟨bump,less⟩ := capStep z ff fg n i bd ca cb ht
  have step := bumpSum lm (fun _ e => ((ht _).mp e).1) (fn842.mp ca.1) (fn842.mp cb.1)
    c1 c2 bump n less
  rw [b.sum.next,← add_assoc,ih,er _ _ ca _ _ c1,er _ _ cb _ _ c2,← b.level i T ht]
  exact step

theorem digitFunction (h : d.Inputs K) (ff : fn (el X) d.num f) (n : NatI h.zf) :
    ∃ F, fn (el X) d.N F ∧ ∀ x a, ap f x a →
      ∀ j, ap F x j ↔ ap a n.val j := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨F,fF,eF⟩ := (zf842 h.zf).assign X
    (fun x j => ∃ a, IU842.G f x a ∧ IU842.G a n.val j) (by fm) d.N (by
      intro x xx
      obtain ⟨a,⟨na,xa⟩,_⟩ := ff.2 _ xx
      refine ⟨_,⟨a,xa,digitAt h.zf na.1 n⟩,?_⟩
      rintro j ⟨b,xb,bj⟩
      obtain rfl := apUnique ff xa xb
      exact apUnique na.1 bj (digitAt h.zf na.1 n))
    (fun _ _ _ ⟨_,xa,aj⟩ => (apTyped (apTyped ff.1 xa).2.1.1 aj).2)
  refine ⟨F,fn842.mp fF,fun x a xa j => (eF _ _).trans ⟨?_,fun aj =>
    ⟨(apTyped ff.1 xa).1,a,xa,aj⟩⟩⟩
  rintro ⟨_,b,xb,bj⟩
  exact apUnique ff xb xa ▸ bj
end
end IU841.Link
