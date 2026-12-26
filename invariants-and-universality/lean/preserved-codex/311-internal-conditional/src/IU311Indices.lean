import IU311Coding
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

def Free (M : Model.{u}) (d u i : M.obj) :=
  M.mem i d ∧ ¬ ∃ y, M.atPair u i y
def atBit (M : Model.{u}) (f i : M.obj) (k : N M) :=
  asN M (read M f (M.ordered i k.v))

structure Indices (M : Model.{u}) (d u f : M.obj) : Prop where
  inj : ∀ i j, Free M d u i → Free M d u j → ∀ k l,
    atBit M f i k = atBit M f j l → i = j ∧ k = l
  onto : ∀ n : N M, ∃ i, Free M d u i ∧ ∃ k, atBit M f i k = n

variable {d u f r : M.obj}

def oldIx (M : Model.{u}) (f i : M.obj) (k : N M) := cp (asN M (read M f i)) k

theorem indices (hr : Free M d u r) (fi : Injects M d f)
    (fn' : ∀ i, M.mem i d → M.mem (read M f i) M.omega) :
    ∃ g, Indices M d u g := by
  have inj (i j) (hi : Free M d u i) (hj : Free M d u j) (k l)
      (eq : oldIx M f i k = oldIx M f j l) : i = j ∧ k = l := by
    obtain ⟨e,h⟩ := cp_inj eq
    unfold asN at e
    simp only [dite_eq_left (fn' _ hi.1),dite_eq_left (fn' _ hj.1)] at e
    exact ⟨fi _ _ hi.1 hj.1 (congrArg N.v e),h⟩
  let covered (n : N M) := ∃ i, Free M d u i ∧ ∃ k, oldIx M f i k = n
  let closed (A : M.obj) :=
    (∀ n : N M, ¬ covered n → M.mem n.v A) ∧
    ∀ k : N M, M.mem k.v A → M.mem (oldIx M f r k).v A
  obtain ⟨C,hC⟩ := sep M.omega (p:=fun t => ∀ A, closed A → M.mem t A)
    (by unfold closed covered Free Sets.atPair oldIx; obj311)
  have inc : closed C := by
    constructor
    · exact fun n h => (hC _).mpr ⟨n.ok,fun _ ha => ha.1 n h⟩
    · exact fun k h => (hC _).mpr ⟨N.ok _,fun _ ha => ha.2 k (((hC _).mp h).2 _ ha)⟩
  obtain ⟨B,hB⟩ := sep M.omega (p:=fun t => ¬ covered (asN M t) ∨
      ∃ k : N M, M.mem k.v C ∧ (oldIx M f r k).v = t)
    (by unfold covered Free Sets.atPair oldIx; obj311)
  have cb : closed B := by
    constructor
    · exact fun n h => (hB _).mpr ⟨n.ok,.inl (by rwa [asN_v])⟩
    · intro k h
      have mem : M.mem k.v C := by
        rcases ((hB _).mp h).2 with h|⟨i,hi,e⟩
        · rw [asN_v] at h
          exact inc.1 _ h
        · exact e ▸ inc.2 _ hi
      exact (hB _).mpr ⟨N.ok _,.inr ⟨k,mem,rfl⟩⟩
  let use (i : M.obj) (k : N M) := i = r ∧ M.mem k.v C
  have iff (i) (hi : Free M d u i) (k) : M.mem (oldIx M f i k).v C ↔ use i k := by
    constructor
    · intro h
      have e := ((hB _).mp (((hC _).mp h).2 B cb)).2
      rw [asN_v] at e
      obtain ⟨l,hl,eq⟩ := e.resolve_left (fun h => h ⟨_,hi,k,rfl⟩)
      obtain ⟨rfl,rfl⟩ := inj _ _ hr hi l k (N.ext eq)
      exact ⟨rfl,hl⟩
    · rintro ⟨rfl,h⟩
      exact inc.2 k h
  let code (i : M.obj) (k : N M) := if use i k then k else oldIx M f i k
  let entry := fun z => pick M.empty (fun v => ∃ i, Free M d u i ∧ ∃ k : N M,
    z = M.ordered i k.v ∧ v = (code i k).v)
  obtain ⟨g,_,eg⟩ := map_exists (PairBound M d M.omega) (f:=entry) (by
    unfold entry Free Sets.atPair code use oldIx
    repeat' first | with_reducible apply V.pick | with_reducible apply Num.cond | step311)
  have spec (i) (hi : Free M d u i) (k : N M) : atBit M g i k = code i k := by
    have e : entry (M.ordered i k.v) = (code i k).v := by
      apply pick_spec ⟨_,hi,k,rfl,rfl⟩
      rintro v ⟨j,_,l,eq,rfl⟩
      obtain ⟨rfl,ee⟩ := op_inj eq
      rw [N.ext ee]
    rw [atBit,eg _ (pair_mem hi.1 k.ok),e,asN_v]
  refine ⟨g,fun i j hi hj k l e => ?_,fun n => ?_⟩
  · rw [spec _ hi,spec _ hj] at e
    unfold code at e
    split at e <;> split at e
    · rename_i a b
      exact ⟨a.1.trans b.1.symm,e⟩
    · rename_i a b
      exact (b ((iff _ hj l).mp (e ▸ a.2))).elim
    · rename_i a b
      exact (a ((iff _ hi k).mp (e.symm ▸ b.2))).elim
    · exact inj i j hi hj k l e
  · by_cases h : M.mem n.v C
    · exact ⟨_,hr,n,by rw [spec _ hr]; unfold code; rw [ite_eq_left (show use r n from ⟨rfl,h⟩)]⟩
    have e : covered n := Classical.byContradiction fun hn => h (inc.1 _ hn)
    obtain ⟨i,hi,k,rfl⟩ := e
    exact ⟨_,hi,k,by rw [spec _ hi]; unfold code; rw [ite_eq_right (show ¬ use i k from
      fun u => h ((iff _ hi _).mpr u))]⟩

end IU311Internal
