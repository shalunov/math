import IU611PairOrd

/-! Internally transporting membership to the assigned ordinal. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u
variable {M : Sets.{u}} [z : ZF M]

local infixl:80 " ◃ " => get M
open F T
variable {B f x y : M.obj}
variable {a r d g t e i j : M.obj}
variable {p h η c w : M.obj}

def Entry (M : Sets.{u}) (p a t f η n : M.obj) :=
  n = get M (get M p M.empty) η ∨ n = get M (get M p M.one) (get M f a) ∨
    ∃ i j, M.mem i t ∧ M.mem j t ∧ M.mem i j ∧
      n = get M (get M p M.two) (get M (get M p (get M f i)) (get M f j))

def Code (M : Sets.{u}) (p a t f η c : M.obj) :=
  ∀ n, M.mem n c ↔ Entry M p a t f η n

def Assigned (M : Sets.{u}) (p h a c : M.obj) :=
  ∃ t r f η, TC M a t ∧ M.atPair h a r ∧ Ranked M t r f ∧
    M.mem η M.omegaOne ∧ Image M f t η ∧ Code M p a t f η c

namespace F

def tc (a t : Nat) := conj (.mem a t) (conj (trans t)
  (.all (.imp (.mem (a+1) 0) (.imp (trans 0) (sub (t+1) 0)))))

omit z in
@[simp] theorem tcH {s : Nat → M.obj} {i j : Nat} :
    Formula.holds M.mem s (tc i j) ↔ TC M (s i) (s j) := by simp [tc,TC,push]

def entry (p a t f η n o u v : Nat) :=
  disj (T.eq (.var n) (.app (.app (.var p) (.var o)) (.var η)))
    (disj (T.eq (.var n) (.app (.app (.var p) (.var u)) (.app (.var f) (.var a))))
      (ex (ex (conj (.mem 1 (t+2)) (conj (.mem 0 (t+2)) (conj (.mem 1 0)
        (T.eq (.var (n+2)) (.app (.app (.var (p+2)) (.var (v+2)))
          (.app (.app (.var (p+2)) (.app (.var (f+2)) 1)) (.app (.var (f+2)) 0))))))))))

end F

theorem assignedDef (p h : M.obj) : DefRel M (Assigned M p h) := by
  let code := Formula.all (iffP (.mem 0 5) (entry 7 6 4 2 1 0 10 11 12))
  let form := ex (ex (ex (ex (conj (tc 5 3) (conj (edge 7 5 2)
    (conj (ranked 3 2 1 8) (conj (.mem 0 8) (conj (image 1 3 0) code))))))))
  refine ⟨form,push p (push h (push M.omegaOne (push M.empty (push M.one (env M.two))))),
    fun a c => ?_⟩
  simp [form,code,ranked,entry,push,eval,env,Assigned,Code,Ranked,Entry]

theorem natBelow {x : M.obj} (h : M.mem x M.omega) : M.mem x M.omegaOne :=
  (z.omegaOne_spec _).mpr ⟨natOrdinal h,subsetInj (omegaTrans M _ h)⟩

theorem tags (M : Sets.{u}) [Z : ZF M] :
    M.mem M.empty M.omegaOne ∧ M.mem M.one M.omegaOne ∧ M.mem M.two M.omegaOne :=
  ⟨natBelow Z.infinity.1.1,natBelow (Z.infinity.1.2 _ Z.infinity.1.1),
    natBelow (Z.infinity.1.2 _ (Z.infinity.1.2 _ Z.infinity.1.1))⟩

theorem entryBelow (hp : PairOrd M p) (ha : M.mem a t) (hf : Ranked M t r f)
    (hη : M.mem η M.omegaOne) {n : M.obj} (hn : Entry M p a t f η n) : M.mem n M.omegaOne := by
  obtain ⟨h0,h1,h2⟩ := tags M
  rcases hn with rfl|rfl|⟨i,j,hi,hj,_,rfl⟩
  · exact hp.1 _ _ h0 hη
  · exact hp.1 _ _ h1 (getVal hf.1 ha)
  exact hp.1 _ _ h2 (hp.1 _ _ (getVal hf.1 hi) (getVal hf.1 hj))

/-- Countability of one code uses one injection of T(a) into ω. This
injection is never a parameter of the code or of the assignment. -/
theorem codeCountable (hc : Code M p a t f η c) (ht : M.AtMost t M.omega) :
    M.AtMost c M.omega := by
  obtain ⟨q,hq⟩ := pairNatExists (M := M)
  obtain ⟨g,hg,hi⟩ := ht
  let P := fun x n => (x = p ◃ M.empty ◃ η ∧ n = M.empty) ∨
    (x = p ◃ M.one ◃ (f ◃ a) ∧ n = M.one) ∨
      ∃ i j, M.mem i t ∧ M.mem j t ∧ x = p ◃ M.two ◃ (p ◃ (f ◃ i) ◃ (f ◃ j)) ∧
        n = M.succ (M.succ (q ◃ (g ◃ i) ◃ (g ◃ j)))
  have dp : DefRel M P := by
    let lower := ex (ex (conj (.mem 1 6) (conj (.mem 0 6)
      (conj (T.eq 3 (.app (.app 4 12) (.app (.app 4 (.app 7 1)) (.app 7 0))))
        (T.eq 2 (.succ (.succ (.app (.app 8 (.app 9 1)) (.app 9 0)))))))))
    let form := disj (conj (T.eq 1 (.app (.app 2 8) 11)) (.eq 0 8))
      (disj (conj (T.eq 1 (.app (.app 2 9) (.app 5 3))) (.eq 0 9)) lower)
    refine ⟨form,push p (push a (push t (push f (push q (push g
      (push M.empty (push M.one (push M.two (env η))))))))),fun x n => ?_⟩
    simp [form,lower,eval,push,env,P]
  have h0 := z.infinity.1.1
  have h1 : M.mem M.one M.omega := z.infinity.1.2 _ h0
  refine leastLabel dp ?_ ?_
  · intro x hx
    rcases (hc x).mp hx with rfl|rfl|⟨i,j,hi,hj,_,rfl⟩
    · exact ⟨_,h0,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,h1,.inr (.inl ⟨rfl,rfl⟩)⟩
    exact ⟨_,z.infinity.1.2 _ (z.infinity.1.2 _ (hq.1 _ _ (getVal hg hi) (getVal hg hj))),
      .inr (.inr ⟨i,j,hi,hj,rfl,rfl⟩)⟩
  rintro x y n h k
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨i,j,hi',hj,rfl,rfl⟩ <;>
    rcases k with ⟨rfl,e⟩|⟨rfl,e⟩|⟨u,v,hu,hv,rfl,e⟩
  · rfl
  · exact (nonzero _ e.symm).elim
  · exact (nonzero _ e.symm).elim
  · exact (nonzero _ e).elim
  · rfl
  · exact (nonzero _ (succEq h0 (z.infinity.1.2 _ (hq.1 _ _ (getVal hg hu)
      (getVal hg hv))) e).symm).elim
  · exact (nonzero _ e).elim
  · exact (nonzero _ (succEq (z.infinity.1.2 _ (hq.1 _ _ (getVal hg hi')
      (getVal hg hj))) h0 e)).elim
  have h := hq.1 _ _ (getVal hg hi') (getVal hg hj)
  have k := hq.1 _ _ (getVal hg hu) (getVal hg hv)
  obtain ⟨e₁,e₂⟩ := hq.2 _ _ _ _ (getVal hg hi') (getVal hg hj) (getVal hg hu) (getVal hg hv)
    (succEq h k (succEq (z.infinity.1.2 _ h) (z.infinity.1.2 _ k) e))
  rw [getInj hg hi hi' hu e₁,getInj hg hi hj hv e₂]

theorem codeExists (hp : PairOrd M p) (hw : IsW M w) (ha : M.mem a t)
    (hf : Ranked M t r f) (hη : M.mem η M.omegaOne) (ht : M.AtMost t M.omega) :
    ∃ c, M.mem c w ∧ Code M p a t f η c := by
  obtain ⟨c,hc⟩ := z.separation (entry 1 2 3 4 5 0 6 7 8)
    (push p (push a (push t (push f (push η (push M.empty (push M.one (env M.two))))))))
    M.omegaOne
  have spec : Code M p a t f η c := by
    intro n
    rw [hc]
    simp only [entry,disjH,exH,conjH,memH,T.eqH,eval,push,env]
    exact ⟨And.right,fun k => ⟨entryBelow hp ha hf hη k,k⟩⟩
  exact ⟨_,(hw c).mpr ⟨fun _ h => ((hc _).mp h).1,codeCountable spec ht⟩,spec⟩

end IU611
