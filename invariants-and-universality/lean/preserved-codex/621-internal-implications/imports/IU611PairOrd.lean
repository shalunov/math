import IU611MaxLex

/-! The single canonical pairing of countable ordinals. -/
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

theorem countableSucc (h : M.AtMost a M.omega) : M.AtMost (M.succ a) M.omega := by
  obtain ⟨g,hg,hi⟩ := h
  let P := fun i n => (i = a ∧ n = M.empty) ∨ (M.mem i a ∧ n = M.succ (g ◃ i))
  have dp : DefRel M P := by
    refine ⟨disj (conj (.eq 1 2) (blank 0))
      (conj (.mem 1 2) (T.eq 0 (.succ (.app 3 1)))),push a (env g),fun i n => ?_⟩
    simp [P,push,eval,env]
  refine leastLabel dp ?_ ?_
  · intro i hi'
    rcases succMem.mp hi' with hi' | rfl
    · exact ⟨_,z.infinity.1.2 _ (getVal hg hi'),.inr ⟨hi',rfl⟩⟩
    exact ⟨_,z.infinity.1.1,.inl ⟨rfl,rfl⟩⟩
  rintro x y n (⟨rfl,rfl⟩|⟨hx,rfl⟩) (⟨rfl,e⟩|⟨hy,e⟩)
  · rfl
  · exact (nonzero _ e.symm).elim
  · exact (nonzero _ e).elim
  exact getInj hg hi hx hy (succEq (getVal hg hx) (getVal hg hy) e)

theorem countableSquare (h : M.AtMost a M.omega)
    (sub : ∀ x, M.mem x d → ∃ i j, M.mem i a ∧ M.mem j a ∧ x = M.ordered i j) :
    M.AtMost d M.omega := by
  obtain ⟨g,hg,hi⟩ := h
  obtain ⟨p,hp⟩ := pairNatExists (M := M)
  let P := fun x n => ∃ i j, M.mem i a ∧ M.mem j a ∧ x = M.ordered i j ∧
    n = p ◃ (g ◃ i) ◃ (g ◃ j)
  have dp : DefRel M P := by
    refine ⟨ex (ex (conj (.mem 1 4) (conj (.mem 0 4) (conj (op 3 1 0)
      (T.eq 2 (.app (.app 5 (.app 6 1)) (.app 6 0))))))),
      push a (push p (env g)),fun x n => ?_⟩
    simp [P,push,eval,env]
  refine leastLabel dp ?_ ?_
  · intro x hx
    obtain ⟨i,j,h₁,h₂,e⟩ := sub x hx
    exact ⟨_,hp.1 _ _ (getVal hg h₁) (getVal hg h₂),i,j,h₁,h₂,e,rfl⟩
  rintro x y n ⟨i,j,h₁,h₂,rfl,rfl⟩ ⟨u,v,h₃,h₄,rfl,e⟩
  obtain ⟨h₅,h₆⟩ := hp.2 _ _ _ _ (getVal hg h₁) (getVal hg h₂)
    (getVal hg h₃) (getVal hg h₄) e
  rw [getInj hg hi h₁ h₃ h₅,getInj hg hi h₂ h₄ h₆]

theorem coords {m : M.obj} (h : Key M x m i j) :
    M.mem i (M.succ m) ∧ M.mem j (M.succ m) := by
  rw [succMem,succMem]
  rcases h.2.2.2.2 with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · exact ⟨.inl k,.inr rfl⟩
  rcases (omegaOneOrdinal M).2.2 _ _ h.2.2.1 h.2.2.2.1 with rfl|e|e
  · exact ⟨.inr rfl,.inr rfl⟩
  · exact (k e).elim
  exact ⟨.inr rfl,.inl e⟩

theorem pairOrderRank (hd : PairDomain M d) (hr : PairOrder M d r) :
    ∃ f, Ranked M d r f := by
  apply rankExists (maxLexWellOrder hd hr)
  intro x hx e he
  obtain ⟨m,i,j,h⟩ := (hd _).mp hx
  apply countableSquare (countableSucc (((z.omegaOne_spec _).mp h.2.1).2))
  intro y hy
  obtain ⟨hy',k⟩ := (he _).mp hy
  obtain ⟨n,u,v,g⟩ := (hd _).mp hy'
  have hnm : M.mem n (M.succ m) :=
    succMem.mpr (((orderAt hd hr g h).mp k).imp id And.left)
  have tr := succTrans (((z.omegaOne_spec _).mp h.2.1).1.1)
  have sub : M.sub (M.succ n) (M.succ m) := fun a ha =>
    (succMem.mp ha).elim (tr _ hnm a) (fun e => e.symm ▸ hnm)
  exact ⟨u,v,sub _ (coords g).1,sub _ (coords g).2,g.1⟩

def PairOrd (M : Sets.{u}) (p : M.obj) : Prop :=
  (∀ i j, M.mem i M.omegaOne → M.mem j M.omegaOne →
    M.mem (get M (get M p i) j) M.omegaOne) ∧
  ∀ i j k l, M.mem i M.omegaOne → M.mem j M.omegaOne →
    M.mem k M.omegaOne → M.mem l M.omegaOne →
    get M (get M p i) j = get M (get M p k) l → i = k ∧ j = l

def CanonicalPair (M : Sets.{u}) (p : M.obj) :=
  ∃ d r f, PairDomain M d ∧ PairOrder M d r ∧ Ranked M d r f ∧
    ∀ i j, M.mem i M.omegaOne → M.mem j M.omegaOne →
      get M (get M p i) j = get M f (M.ordered i j)

theorem canonicalPair : ∃ p, CanonicalPair M p ∧ PairOrd M p := by
  obtain ⟨d,r,hd,hr⟩ := orderExists M
  obtain ⟨f,hf⟩ := pairOrderRank hd hr
  have memD (i j) (hi : M.mem i M.omegaOne) (hj : M.mem j M.omegaOne) :
      M.mem (M.ordered i j) d := by
    obtain ⟨m,h⟩ := keyExists hi hj
    exact (hd _).mpr ⟨m,i,j,h⟩
  obtain ⟨B,hb⟩ := powerMaps M.omegaOne M.omegaOne
  let P := fun i u => ∀ j, M.mem j M.omegaOne → u ◃ j = f ◃ (M.ordered i j)
  have dp : DefRel M P := by
    refine ⟨.all (.imp (.mem 0 3) (ex (conj (op 0 3 1)
      (T.eq (.app 2 1) (.app 5 0))))),push M.omegaOne (env f),fun i u => ?_⟩
    simp [P,eval,push,env]
  have tot (i) (hi : M.mem i M.omegaOne) : ∃ u, M.mem u B ∧ P i u := by
    let Q := fun j t => t = f ◃ (M.ordered i j)
    have dq : DefRel M Q := by
      refine ⟨ex (conj (op 0 3 2) (T.eq 1 (.app 4 0))),push i (env f),fun j t => ?_⟩
      simp [Q,push,eval,env]
    obtain ⟨u,hu,k⟩ := makeGraph (a := M.omegaOne) (b := M.omegaOne) dq
      (fun j hj => ⟨_,getVal hf.1 (memD i j hi hj),rfl⟩)
      (fun _ _ _ _ _ _ h k => h.trans k.symm)
    exact ⟨_,(hb _).mpr hu,fun j hj => (getMap hu hj).trans (k j hj)⟩
  obtain ⟨p,hp,k⟩ := makeGraph dp tot (fun _ _ _ _ hu hv h k =>
    streamEq ((hb _).mp hu) ((hb _).mp hv) (fun i hi => (h i hi).trans (k i hi).symm))
  have eq (i j) (hi : M.mem i M.omegaOne) (hj : M.mem j M.omegaOne) :
      p ◃ i ◃ j = f ◃ (M.ordered i j) := by
    rw [getMap hp hi]
    exact k _ hi _ hj
  refine ⟨p,⟨d,r,f,hd,hr,hf,eq⟩,?_,?_⟩
  · intro i j hi hj
    rw [eq i j hi hj]
    exact getVal hf.1 (memD _ _ hi hj)
  intro i j u v hi hj hu hv he
  rw [eq i j hi hj,eq u v hu hv] at he
  exact orderedEq.mp (rankInj (maxLexWellOrder hd hr) (fullDown _ _) hf
    (memD _ _ hi hj) (memD _ _ hu hv) he)

end IU611
