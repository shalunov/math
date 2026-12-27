import IU611PairNat

/-! Countable choice for reals inside the model, directly from AD. -/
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

variable {P : M.obj → M.obj → Prop}

theorem binarySet (B : M.obj) (dp : DefRel M P) :
    ∃ a, Square M a B ∧ ∀ x y, M.mem x B → M.mem y B →
      (M.atPair a x y ↔ P x y) := by
  obtain ⟨p,s,hp⟩ := dp
  let r := liftRen (liftRen (fun i => i+2))
  obtain ⟨a,ha⟩ := z.separation (ex (ex (conj (op 2 1 0)
    (conj (.mem 1 3) (conj (.mem 0 3) (ren r p)))))) (push B s) (rect M B B)
  have spec (t) : M.mem t a ↔ ∃ x y, t = M.ordered x y ∧ M.mem x B ∧ M.mem y B ∧ P x y := by
    have h (x y) : (ren r p).holds M.mem (push y (push x (push t (push B s)))) ↔
        P x y := by
      refine (renH p ?_).trans (hp x y)
      rintro (_ | _ | i)
      all_goals rfl
    rw [ha]
    simp [h,push]
    rintro x y rfl hx hy _
    exact rectMem hx hy
  refine ⟨a,?_,fun x y hx hy => ?_⟩
  · intro t ht
    obtain ⟨x,y,e,hx,hy,_⟩ := (spec _).mp ht
    exact ⟨x,y,hx,hy,e⟩
  rw [Sets.atPair,spec]
  constructor
  · rintro ⟨i,j,e,_,_,h⟩
    obtain ⟨rfl,rfl⟩ := orderedEq.mp e
    exact h
  exact fun h => ⟨_,_,rfl,hx,hy,h⟩

theorem constantStreams (hb : Space M B) : ∃ f, M.Map f M.omega B ∧
    ∀ n, M.mem n M.omega → f ◃ n ◃ M.empty = n := by
  let Q := fun n t => ∀ i, M.mem i M.omega → t ◃ i = n
  have dp : DefRel M Q := ⟨.all (.imp (.mem 0 3) (T.eq (.app 1 0) 2)),env M.omega,
    fun n t => by simp [Q,push,env,eval]⟩
  have ht (n) (hn : M.mem n M.omega) : ∃ t, M.mem t B ∧ Q n t := by
    obtain ⟨t,ht,k⟩ := makeGraph (a := M.omega) (b := M.omega) (P := fun _ v => v = n)
      ⟨.eq 0 2,env n,fun _ _ => Iff.rfl⟩ (fun _ _ => ⟨_,hn,rfl⟩)
      (fun _ _ _ _ _ _ h k => h.trans k.symm)
    exact ⟨_,(hb _).mpr ht,fun i hi => (getMap ht hi).trans (k i hi)⟩
  obtain ⟨f,hf,e⟩ := makeGraph dp ht (fun _ _ _ _ hv hw h k =>
    streamEq ((hb _).mp hv) ((hb _).mp hw) (fun i hi => (h i hi).trans (k i hi).symm))
  exact ⟨_,hf,fun n hn => by rw [getMap hf hn]; exact e n hn _ z.infinity.1.1⟩

theorem countableChoice (ad : AD M) (hb : Space M B) (dp : DefRel M P)
    (h : ∀ n, M.mem n M.omega → ∃ t, M.mem t B ∧ P n t) :
    ∃ s, M.Map s M.omega B ∧ ∀ n, M.mem n M.omega → P n (s ◃ n) := by
  obtain ⟨p,s,hp⟩ := dp
  let Q := fun x y => ¬ P (x ◃ M.empty) y
  have dq : DefRel M Q := by
    let r := fun i : Nat => match i with
      | 0 => 1
      | 1 => 0
      | k+2 => k+4
    refine ⟨neg (ex (conj (T.eq 0 (.app 2 3)) (ren r p))),push M.empty s,fun x y => ?_⟩
    have he (t) : (ren r p).holds M.mem (push t (push y (push x (push M.empty s)))) ↔
        P t y := by
      refine (renH p ?_).trans (hp t y)
      rintro (_ | _ | i)
      all_goals rfl
    simp [he,eval,push,Q]
  obtain ⟨A,ha,hs⟩ := binarySet B dq
  rcases ad B hb A ha with ⟨f,hf,hc,hw⟩ | ⟨f,hf,_,hw⟩
  · obtain ⟨x,hx⟩ := zeroStream hb
    obtain ⟨y,hy,ok⟩ := h _ (natVal hb (getVal hf hx) z.infinity.1.1)
    have k := (hs _ _ (hf.2 _ hy).1 hy).mp (hw _ hy)
    have e := causalAt hb hf hc z.infinity.1.1 hx hy (fun _ hi => (z.empty_spec _ hi).elim)
    rw [e,getMap hf hy] at ok
    exact (k ok).elim
  obtain ⟨g,hg,k⟩ := constantStreams hb
  obtain ⟨t,ht,he⟩ := compose hg hf
  refine ⟨_,ht,fun n hn => ?_⟩
  have hn' : ¬ Q (M.app g n) (M.app f (M.app g n)) := fun h' =>
    hw _ (hg.2 _ hn).1 ((hs _ _ (hg.2 _ hn).1 (hf.2 _ (hg.2 _ hn).1).1).mpr h')
  have first := k n hn
  rw [getMap hg hn] at first
  rw [getMap ht hn,he _ hn]
  unfold Q at hn'
  rw [first] at hn'
  exact Classical.byContradiction hn'

end IU611
