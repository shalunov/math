import IU611Shift

/-! An internal Gale–Stewart game on pairs of increasing sequences.
I tries to force a predicate on x₀ < y₀ < x₁ < y₁ < … . The first
player to violate an inequality loses. -/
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

def Left (M : Sets.{u}) (x y n : M.obj) := M.mem (get M x n) (get M y n)
def Right (M : Sets.{u}) (x y n : M.obj) := M.mem (get M y n) (get M x (M.succ n))
def Legal (M : Sets.{u}) (x y : M.obj) : Prop :=
  ∀ i, M.mem i M.omega → Left M x y i ∧ Right M x y i

def FirstWins (M : Sets.{u}) (P : M.obj → M.obj → Prop) (x y : M.obj) : Prop :=
  (∀ n, M.mem n M.omega → (∀ i, M.mem i (M.succ n) → Left M x y i) → Right M x y n) ∧
  ((∀ i, M.mem i M.omega → Left M x y i) → P x y)

variable {P : M.obj → M.obj → Prop} {v u : M.obj}

theorem firstDual (h : ¬ FirstWins M P x y) {n : M.obj} (hn : M.mem n M.omega)
    (k : ∀ i, M.mem i n → Right M x y i) : Left M x y n := by
  apply Classical.byContradiction
  intro hn'
  apply h
  refine ⟨fun j hj h' => ?_, fun l => (hn' (l n hn)).elim⟩
  rcases (omegaOrdinal M).2.2 _ _ hn hj with rfl | hnj | hjn
  · exact (hn' (h' _ (succMem.mpr (Or.inr rfl)))).elim
  · exact (hn' (h' _ (succMem.mpr (Or.inl hnj)))).elim
  exact k _ hjn

theorem firstAgreement (hb : Space M B) (hx : M.mem x B)
    (h : FirstWins M P x y) (k : FirstWins M P v u)
    (h0 : y ◃ M.empty = M.succ (x ◃ M.empty)) (k0 : v ◃ M.empty = x ◃ M.empty)
    (hu : ∀ i, M.mem i M.omega → u ◃ i = x ◃ (M.succ i))
    (hy : ∀ i, M.mem i M.omega → y ◃ (M.succ i) = v ◃ (M.succ i)) :
    Legal M x y ∧ P x y ∧ P v u := by
  let A := fun n => ∀ j, M.mem j n → Left M x y j ∧ Left M v u j
  have dp : DefPred M A := by
    refine ⟨.all (.imp (.mem 0 1) (conj (T.mem (.app 2 0) (.app 3 0))
      (T.mem (.app 4 0) (.app 5 0)))),push x (push y (push v (env u))),fun n => ?_⟩
    simp [A,Left,push,env,eval]
  have all : ∀ n, M.mem n M.omega → A n := by
    refine induct dp (fun _ h' => (z.empty_spec _ h').elim) ?_
    intro n hn ih j hj
    rcases succMem.mp hj with h' | rfl
    · exact ih j h'
    have l : Left M x y j := by
      unfold Left
      rcases pred hn with rfl | ⟨i,hi,rfl⟩
      · rw [h0]; exact succMem.mpr (Or.inr rfl)
      rw [hy _ hi,←hu _ hi]
      exact k.1 i hi (fun t ht => (ih t ht).2)
    have r := h.1 j hn (fun i hi =>
      (succMem.mp hi).elim (fun t => (ih i t).1) (fun e => e.symm ▸ l))
    refine ⟨l,?_⟩
    unfold Left
    rw [hu _ hn]
    rcases pred hn with rfl | ⟨i,hi,rfl⟩
    · rw [k0]
      exact (natOrdinal (natVal hb hx (z.infinity.1.2 _ hn))).1 _ r _ l
    rw [←hy _ hi]
    exact r
  have both (i) (hi : M.mem i M.omega) := all _ (z.infinity.1.2 _ hi) i (succMem.mpr (Or.inr rfl))
  exact ⟨fun i hi => ⟨(both i hi).1,h.1 i hi (fun j hj => (all _ (z.infinity.1.2 _ hi) j hj).1)⟩,
    h.2 (fun i hi => (both i hi).1),k.2 (fun i hi => (both i hi).2)⟩

theorem secondAgreement (h : ¬ FirstWins M P x y) (k : ¬ FirstWins M P y u)
    (hu : ∀ i, M.mem i M.omega → u ◃ i = x ◃ (M.succ i)) :
    Legal M x y ∧ ¬ P x y ∧ ¬ P y u := by
  let A := fun n => ∀ j, M.mem j n → Right M x y j ∧ Right M y u j
  have dp : DefPred M A := by
    refine ⟨.all (.imp (.mem 0 1) (conj (T.mem (.app 3 0) (.app 2 (.succ 0)))
      (T.mem (.app 4 0) (.app 3 (.succ 0))))),push x (push y (env u)),fun n => ?_⟩
    simp [A,Right,push,env,eval]
  have all : ∀ n, M.mem n M.omega → A n := by
    refine induct dp (fun _ h' => (z.empty_spec _ h').elim) ?_
    intro n hn ih j hj
    rcases succMem.mp hj with h' | rfl
    · exact ih _ h'
    have r : Right M x y j := by
      unfold Right
      rw [←hu _ hn]
      exact firstDual k hn (fun i hi => (ih i hi).2)
    refine ⟨r,?_⟩
    unfold Right
    rw [hu _ hn]
    exact firstDual h (z.infinity.1.2 _ hn) (fun i hi =>
      (succMem.mp hi).elim (fun t => (ih i t).1) (fun e => e.symm ▸ r))
  have both (i) (hi : M.mem i M.omega) := all _ (z.infinity.1.2 _ hi) i (succMem.mpr (Or.inr rfl))
  exact ⟨fun i hi => ⟨firstDual h hi (fun j hj => (all i hi j hj).1),(both i hi).1⟩,
    fun hp => h ⟨fun i hi _ => (both i hi).1,fun _ => hp⟩,
    fun hp => k ⟨fun i hi _ => (both i hi).2,fun _ => hp⟩⟩

theorem payoffSet (B : M.obj) (dp : DefRel M P) :
    ∃ a, Square M a B ∧ ∀ x y, M.mem x B → M.mem y B →
      (M.atPair a x y ↔ FirstWins M P x y) := by
  obtain ⟨p,s,hp⟩ := dp
  let r := F.liftRen (F.liftRen (fun i => i+3))
  let game := conj
    (.all (.imp (.mem 0 5)
      (.imp (.all (.imp (T.mem 0 (.succ 1)) (T.mem (.app 3 0) (.app 2 0))))
        (T.mem (.app 1 0) (.app 2 (.succ 0))))))
    (.imp (.all (.imp (.mem 0 5) (T.mem (.app 2 0) (.app 1 0)))) (ren r p))
  obtain ⟨a,ha⟩ := z.separation (ex (ex (conj (op 2 1 0)
    (conj (.mem 1 3) (conj (.mem 0 3) game))))) (push B (push M.omega s)) (rect M B B)
  have spec (t) : M.mem t a ↔ ∃ x y, t = M.ordered x y ∧ M.mem x B ∧ M.mem y B ∧
      FirstWins M P x y := by
    have h (x y) : (ren r p).holds M.mem (push y (push x (push t (push B (push M.omega s))))) ↔
        P x y := by
      refine (renH p ?_).trans (hp x y)
      rintro (_ | _ | i)
      all_goals rfl
    rw [ha]
    simp [game,h,eval,push,FirstWins,Left,Right]
    rintro x y rfl hx hy _ _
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

/-- Any definable two-column test agrees on a legal play and its
interchange with one endpoint deleted and one initial term allowed to change. -/
theorem race (ad : AD M) (dp : DefRel M P) :
    ∃ x y v u, Baire M x ∧ Baire M y ∧ Baire M v ∧ Baire M u ∧ Legal M x y ∧
      (∀ i, M.mem i M.omega → u ◃ i = x ◃ (M.succ i)) ∧
      (∀ i, M.mem i M.omega → y ◃ (M.succ i) = v ◃ (M.succ i)) ∧
      (P x y ↔ P v u) := by
  obtain ⟨B,hb⟩ := powerMaps M.omega M.omega
  obtain ⟨a,ha,spec⟩ := payoffSet B dp
  rcases ad B hb a ha with ⟨f,hf,hs,win⟩ | ⟨f,hf,hs,win⟩
  · have won (y) (hy : M.mem y B) : FirstWins M P (f ◃ y) y := by
      rw [getMap hf hy]
      exact (spec _ _ (hf.2 _ hy).1 hy).mp (win y hy)
    obtain ⟨y,u,hy,hu,h0,k0,et,es⟩ := pairFirst hb hf hs
    obtain ⟨legal,l,r⟩ := firstAgreement hb (getVal hf hy) (won y hy) (won u hu) h0 k0 et es
    exact ⟨_,_,_,_,(hb _).mp (getVal hf hy),(hb _).mp hy,(hb _).mp (getVal hf hu),
      (hb _).mp hu,legal,et,es,iff_of_true l r⟩
  have won (x) (hx : M.mem x B) : ¬ FirstWins M P x (f ◃ x) := by
    rw [getMap hf hx]
    exact fun h => win _ hx ((spec _ _ hx (hf.2 _ hx).1).mpr h)
  obtain ⟨x,hx,_,e⟩ := pairSecond hb hf hs
  have et := fun i hi => (e i hi).symm
  obtain ⟨legal,l,r⟩ := secondAgreement (won x hx) (won _ (getVal hf hx)) et
  exact ⟨_,_,_,_,(hb _).mp hx,(hb _).mp (getVal hf hx),(hb _).mp (getVal hf hx),
    (hb _).mp (getVal hf (getVal hf hx)),legal,et,fun _ _ => rfl,iff_of_false l r⟩

end IU611
