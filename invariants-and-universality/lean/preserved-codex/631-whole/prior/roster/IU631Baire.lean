import IU631Prefix
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}

variable {p : N M} {T U : M.obj}
def Forces (T : M.obj) (i w t : N M) :=
  lo w < lo t ∧ Pre w t ∧ ∀ x, Extends t x → Test T i x

theorem forcesD (T : M.obj) (hi : Num A i) (hj : Num A j) (hk : Num A k) :
    D A (fun a => Forces T (i a) (j a) (k a)) := by
  unfold Forces
  repeat' first | with_reducible apply extendsD | word1

theorem forceMore (t : Schedule p T) (j w : N M) : ∃ v, Forces T j w v := by
  obtain ⟨y,h,e⟩ := t.2 j (tape (look w)) (lo w)
  obtain ⟨m,k⟩ := t.1 _ _ e
  let l := S (cp (lo w) (cp (topSlot p) m))
  have wl : lo w < l := ltS.mpr (cpL _ _)
  let f := fun i => if i < lo w then look w i else bit y i
  have hf : Inside f := graph_exists (by unfold f; wordsM)
  refine ⟨tab l f,by rw [lo_tab]; exact wl,⟨by rw [lo_tab]; exact .inr wl,?_⟩,?_⟩
  · intro i u
    rw [look_tab hf (IU823FO.trans u wl)]
    exact (ite_eq_left u).symm
  · intro x hx
    apply k
    intro s hs a ha
    have li : cp s a < l := ltS.mpr (ll (.inr (cpBound (usedBound hs) ha)) (cpR _ _))
    apply (bitIff _ _ _).mp
    rw [hx _ (by rwa [lo_tab]),look_tab hf li]
    unfold f
    split
    next q =>
      have eq := (bitIff _ _ _).mpr (h _ hs a (llt (cpR _ _) q))
      rw [tapeBit] at eq
      exact eq.symm
    next => exact (bit_bool _ _).symm

def forceStep (T : M.obj) (i w : N M) := least (Forces T i w)

theorem forceStepD (T : M.obj) : Step (M:=M) (forceStep T) :=
  by
    intro Γ A i j u v
    exact leastNum (P:=fun a => Forces T (i a) (j a)) (forcesD T u.up v.up (Num.norm (V.last _)))

theorem forceStepSpec (t : Schedule p T) (i w : N M) : Forces T i w (forceStep T i w) :=
  leastSpec (P:=Forces T i w)
    (forcesD T (Num.const _) (Num.const _) (Num.norm (V.root M))) (forceMore t i w)

theorem iterationIn {f : N M → N M → N M} (h : Step f) (b : N M) :
    Inside (iter b f) := by
  apply graph_exists
  apply Num.iter (s:=fun _ => f) (Num.const _) (Num.norm (V.root M))
  exact h (Num.norm (V.last _).up) (Num.norm (V.last _))

theorem limInside {u : Fn M} (h : Inside u) : Inside (lim u) :=
  graph_exists (((FnV.fixed h).call (Num.norm (V.root M)).s).look (Num.norm (V.root M)))

theorem extendsChain {u : Fn M} (h : Chain u) (n : N M) :
    Extends (u n) (tape (lim u)) := fun i e =>
  ((limInside h.internal).bit_tape i).trans (congrArg IU823FO.bool (h.readout e))

theorem pullPre {u v : N M} {x : Real M} (h : Pre u v) (e : Extends v x) : Extends u x :=
  fun i hi => (e i (tll hi h.1)).trans (congrArg IU823FO.bool (h.2 i hi).symm)

theorem baireIn (M : Model.{u}) : BaireLaw M := by
  intro p T U t u
  let f := fun i w => forceStep U i (forceStep T i w)
  have hf : Step f := fun a b => forceStepD U a (forceStepD T a b)
  let seq := iter 0 f
  have step (i) : seq (S i) = forceStep U i (forceStep T i (seq i)) :=
    iter_succ _ hf _
  have chain : Chain seq := by
    refine ⟨iterationIn hf 0,?_,?_⟩
    · intro n
      rw [step]
      exact IU823FO.trans (forceStepSpec t n _).1 (forceStepSpec u n _).1
    · intro n
      rw [step]
      exact (forceStepSpec t n _).2.1.trans (forceStepSpec u n _).2.1
  have ex (i) := extendsChain chain (S i)
  refine ⟨tape (lim seq),fun i => ?_,fun i => ?_⟩
  · have h := ex i
    rw [step] at h
    exact (forceStepSpec t i _).2.2 _ (pullPre (forceStepSpec u i _).2.1 h)
  · have h := ex i
    rw [step] at h
    exact (forceStepSpec u i _).2.2 _ h

theorem omitted (l : Linear M T) (ord : OrderedLaw M T) (B : M.obj) (hw : Functional M U) :
    ∃ z : Real M, ∀ p, Small p (Common M T B U p z) :=
  simultaneousEscape l ord (baireIn M) B hw
end IU631FO
