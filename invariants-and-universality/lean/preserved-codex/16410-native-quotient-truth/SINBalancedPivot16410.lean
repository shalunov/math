import SINHalfBudget16410

/-! A genuinely internally chosen median edge. Prefix mass below the
pivot and suffix mass above it are both strictly smaller than the
half-threshold, from one actual disjoint allocation and no real-valued
arithmetic presumed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6400000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

def PrefixNumerator (M : ZFCModel.{0}) (num alloc i P : M.obj) : Prop :=
  ∀ z, M.mem z P ↔ M.mem z num ∧ ∃ j, M.mem j i ∧ M.atPair alloc j z

def SuffixNumerator (M : ZFCModel.{0}) (num alloc n i P : M.obj) : Prop :=
  ∀ z, M.mem z P ↔ M.mem z num ∧ ∃ j, M.mem j n ∧ ¬M.mem j i ∧ M.atPair alloc j z

private theorem dPrefixNumerator (M : ZFCModel.{0}) (num alloc i p : Nat) :
    M.D (fun s => PrefixNumerator M (s num) (s alloc) (s i) (s p)) := by unfold PrefixNumerator; sets16410

theorem prefix_numerator_exists (M : ZFCModel.{0}) (num alloc i : M.obj) :
    ∃ P, PrefixNumerator M num alloc i P := by
  exact M.cut num (push i (M.env alloc))
    (fun s => ∃ j, M.mem j (s 1) ∧ M.atPair (s 2) j (s 0)) (by sets16410)

theorem suffix_numerator_exists (M : ZFCModel.{0}) (num alloc n i : M.obj) :
    ∃ P, SuffixNumerator M num alloc n i P := by
  exact M.cut num (push n (push i (M.env alloc)))
    (fun s => ∃ j, M.mem j (s 1) ∧ ¬M.mem j (s 2) ∧ M.atPair (s 3) j (s 0)) (by sets16410)

private theorem below_empty {den scale : M.obj} (dp : den ≠ M.empty) :
    BelowScale M M.empty den scale := by
  obtain ⟨P,hP⟩ := M.cartesian M.empty scale
  have none (x) (hx : M.mem x P) : False := by
    obtain ⟨y,_,hy,_,_⟩ := (hP x).mp hx
    exact M.laws.empty_spec y hy
  refine ⟨P,hP,sub_bound (fun x hx => (none x hx).elim),?_⟩
  rintro ⟨f,fm,_⟩
  exact dp (M.laws.ext _ _ fun x => ⟨fun h => (none _ (fm.2 _ h).1).elim,fun h =>
    (M.laws.empty_spec _ h).elim⟩)

private theorem below_of_empty {num den scale : M.obj} (dp : den ≠ M.empty)
    (none : ∀ x, ¬M.mem x num) : BelowScale M num den scale := by
  have eq : num = M.empty := M.laws.ext _ _ fun x => ⟨fun h => (none _ h).elim,
    fun h => (M.laws.empty_spec _ h).elim⟩
  exact eq.symm ▸ below_empty dp

private theorem reverse_scale {num den d P : M.obj} (fN : FiniteSet M num) (fDen : FiniteSet M den)
    (fd : FiniteSet M d) (p : M.Product num d P) (no : ¬BelowScale M num den d) : M.AtMost den P := by
  rcases finite_card_le_total (finite_product p fN fd) fDen with le|ge
  · exact Classical.byContradiction fun h => no ⟨P,p,le,h⟩
  · exact ge

/-- First prefix reaching half, or the final edge if none reaches half.
Returned numerator subsets are attached to the actual pivot, not to
some independently chosen common denominator. -/
theorem balanced_allocation_pivot {n num den alloc levels powers d d' : M.obj}
    (hn : M.mem n M.omega) (npos : n ≠ M.empty)
    (fNum : FiniteSet M num) (fDen : FiniteSet M den) (dp : den ≠ M.empty)
    (hd' : M.mem d' M.omega) (dbl : TimesTwo M M.two d d')
    (A : WordAllocation M powers levels n num den alloc)
    (tot : BelowScale M num den d) :
    ∃ j L R, M.mem j n ∧ PrefixNumerator M num alloc j L ∧
      SuffixNumerator M num alloc n (M.succ j) R ∧
      BelowScale M L den d' ∧ BelowScale M R den d' := by
  classical
  let Bad i := ∃ S, PrefixNumerator M num alloc i S ∧ ¬BelowScale M S den d'
  let pars := push num (push alloc (push den (M.env d')))
  obtain ⟨B,rb⟩ := M.cut (M.succ n) pars
    (fun s => ∃ S, PrefixNumerator M (s 1) (s 2) (s 0) S ∧ ¬BelowScale M S (s 3) (s 4))
    (D.some ((dPrefixNumerator M 2 3 1 0).both (dBelowScale M 0 4 5).neg))
  have read (i) : M.mem i B ↔ M.mem i (M.succ n) ∧ Bad i := rb i
  have notZero : ¬Bad M.empty := by
    rintro ⟨S,hS,no⟩
    apply no (below_of_empty dp ?_)
    intro x hx
    obtain ⟨_,i,hi,_⟩ := (hS x).mp hx
    exact M.laws.empty_spec i hi
  have pick : ∃ i, M.mem i (M.succ n) ∧ i ≠ M.empty ∧
      (∀ k, M.mem k i → ¬Bad k) ∧ (Bad i ∨ i = n) := by
    by_cases emp : B = M.empty
    · refine ⟨n,(M.mem_succ n n).mpr (.inr rfl),npos,?_ ,.inr rfl⟩
      intro k hk bad
      exact M.laws.empty_spec k (emp ▸ (read k).mpr ⟨(M.mem_succ n k).mpr (.inl hk),bad⟩)
    · obtain ⟨i,hi,min⟩ := M.laws.foundation B emp
      obtain ⟨inTop,bad⟩ := (read i).mp hi
      refine ⟨i,inTop,fun z => notZero (z ▸ bad),?_ ,.inl bad⟩
      intro k ki kb
      have ns : M.Ordinal (M.succ n) := ord_mem M.omega_ord (M.laws.infinity.1.2 _ hn)
      exact min k ki ((read k).mpr ⟨ns.1 _ inTop _ ki,kb⟩)
  obtain ⟨i,inTop,ipos,least,hit⟩ := pick
  have iNat := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ inTop
  rcases M.pred i iNat with zer|⟨j,jNat,rfl⟩
  · exact (ipos zer).elim
  have jn : M.mem j n := by
    rcases (M.mem_succ n (M.succ j)).mp inTop with inN|eq
    · exact M.omega_ord.2.1 _ hn _ inN _ ((M.mem_succ j j).mpr (.inr rfl))
    · exact eq ▸ (M.mem_succ j j).mpr (.inr rfl)
  obtain ⟨L,lRead⟩ := prefix_numerator_exists M num alloc j
  obtain ⟨R,rRead⟩ := suffix_numerator_exists M num alloc n (M.succ j)
  refine ⟨j,L,R,jn,lRead,rRead,Classical.byContradiction (fun fail =>
    least j ((M.mem_succ j j).mpr (.inr rfl)) ⟨L,lRead,fail⟩),?_⟩
  rcases hit with ⟨T,tRead,tBad⟩|atEnd
  · apply Classical.byContradiction
    intro rBad
    have fD : FiniteSet M d' := ⟨d',hd',antisymm (M.refl_bound _) (M.refl_bound _)⟩
    have ts : M.sub T num := fun x hx => ((tRead x).mp hx).1
    have rs : M.sub R num := fun x hx => ((rRead x).mp hx).1
    obtain ⟨X,xProd⟩ := M.cartesian T d'
    obtain ⟨Y,yProd⟩ := M.cartesian R d'
    have tLarge := reverse_scale (finite_sub ts fNum) fDen fD xProd tBad
    have rLarge := reverse_scale (finite_sub rs fNum) fDen fD yProd rBad
    have disj (x) (h : M.mem x T) : ¬M.mem x R := by
      intro xr
      obtain ⟨xx,p,pj,px⟩ := (tRead x).mp h
      obtain ⟨_,q,qn,qj,qx⟩ := (rRead x).mp xr
      obtain ⟨w,_,_,unq⟩ := A.2.1 x xx
      have pw := unq p (A.1 _ _ px).1 px
      have qw := unq q qn qx
      exact qj ((pw.trans qw.symm) ▸ pj)
    exact disjoint_halves_impossible fNum fDen hd' dbl ts rs disj xProd yProd tot tLarge rLarge
  · apply below_of_empty dp
    intro x xr
    obtain ⟨_,q,qn,miss,_⟩ := (rRead x).mp xr
    exact miss (atEnd.symm ▸ qn)

end IU16410.SINMetric

#print axioms IU16410.SINMetric.balanced_allocation_pivot
