import InternalSortedFinite16410

/-! The actual canonical cuts of an internally finite tagged word.
The graph is built by separation and the model's finite ordinal
sort. It is not handed in as a partition hypothesis. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12500000
set_option maxRecDepth 8500

namespace IU16410.DouchaMixed
open ZFCModel
variable {M : ZFCModel.{0}}

def OutsideAt (M : ZFCModel.{0}) (w B i : M.obj) : Prop :=
  ∃ x, M.atPair w i x ∧ ¬M.mem x B

theorem dOutsideAt (M : ZFCModel.{0}) (w B i : Nat) :
    M.D (fun s => OutsideAt M (s w) (s B) (s i)) := by
  unfold OutsideAt
  sets16410

def LatestExterior (M : ZFCModel.{0}) (w B j i : M.obj) : Prop :=
  M.mem j i ∧ OutsideAt M w B j ∧
    ∀ t, M.mem t i → M.mem j t → ¬OutsideAt M w B t

theorem dLatestExterior (M : ZFCModel.{0}) (w B j i : Nat) :
    M.D (fun s => LatestExterior M (s w) (s B) (s j) (s i)) := by
  unfold LatestExterior
  repeat first | apply dOutsideAt | apply D.atom | apply D.both | apply D.every |
    apply D.neg | apply D.imp

/-- A strict colour change between consecutive exterior positions
starts a new block. Zero and the original length are also cut points. -/
def IsBlockCut (M : ZFCModel.{0}) (w tags B z n i : M.obj) : Prop :=
  i = z ∨ i = n ∨ (OutsideAt M w B i ∧
    ∃ j t u, LatestExterior M w B j i ∧ M.atPair tags j t ∧ M.atPair tags i u ∧ t ≠ u)

theorem dIsBlockCut (M : ZFCModel.{0}) (w tags B z n i : Nat) :
    M.D (fun s => IsBlockCut M (s w) (s tags) (s B) (s z) (s n) (s i)) := by
  unfold IsBlockCut
  repeat first | apply dLatestExterior | apply dOutsideAt | apply D.equal | apply D.either |
    apply D.atPair | apply D.both | apply D.some | apply D.neg

private theorem ordinal_cut_order {K a : M.obj} (ok : M.Ordinal a) (sub : M.sub K a) :
    ∃ H, M.WellOrder K H ∧
      (∀ x y, M.mem x K → M.mem y K → (M.atPair H x y ↔ M.mem x y)) ∧
      (∀ x y z, M.mem x K → M.mem y K → M.mem z K →
        M.atPair H x y → M.atPair H y z → M.atPair H x z) := by
  obtain ⟨H,HR⟩ := M.relate K K (M.env a) (fun s => M.mem (s 0) (s 1)) (by sets16410)
  have read (x y) (hx : M.mem x K) (hy : M.mem y K) : M.atPair H x y ↔ M.mem x y :=
    HR.2 _ _ hx hy
  refine ⟨H,⟨?_,?_,?_⟩,read,?_⟩
  · intro x y hx hy
    rw [read x y hx hy,read y x hy hx]
    exact ok.2.2 _ _ (sub _ hx) (sub _ hy)
  · exact fun x hx r => not_self M x ((read x x hx hx).mp r)
  · rintro V subV ⟨x,hx⟩
    obtain ⟨z,hz,min⟩ := M.laws.foundation V (nonempty_set hx)
    exact ⟨z,hz,fun y hy h => min y ((read _ _ (subV _ hy) (subV _ hz)).mp h) hy⟩
  · intro x y z hx hy hz xy yz
    exact (read _ _ hx hz).mpr (ok.2.1 _ (sub _ hz) _
      ((read _ _ hy hz).mp yz) _ ((read _ _ hx hy).mp xy))

/-- An actual increasing bijection with all and only the canonical cut
points. There are k intervals and k+1 cut points. -/
structure CanonicalBlockCuts (M : ZFCModel.{0}) (w tags B n k T g : M.obj) : Prop where
  length : M.mem k M.omega
  exactSet : ∀ i, M.mem i T ↔ M.mem i (M.succ n) ∧ IsBlockCut M w tags B M.empty n i
  map : M.Map g (M.succ k) T
  onto : M.Onto g (M.succ k) T
  order : ∀ i j, M.mem i (M.succ k) → M.mem j (M.succ k) → (M.mem i j ↔ M.mem (M.app g i) (M.app g j))
  start : M.app g M.empty = M.empty
  finish : M.app g k = n

private theorem zero_in_succ {n : M.obj} (hn : M.mem n M.omega) :
    M.mem M.empty (M.succ n) := by
  rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hn with e|h|h
  · exact (M.mem_succ _ _).mpr (.inr e)
  · exact (M.mem_succ _ _).mpr (.inl h)
  · exact (M.laws.empty_spec _ h).elim

/-- Canonical cuts are constructed as a true model set and enumerated
with a strictly increasing internal graph. -/
theorem canonical_cut_roster {w tags B n : M.obj} (hn : M.mem n M.omega) :
    ∃ k T g, CanonicalBlockCuts M w tags B n k T g := by
  obtain ⟨T,read⟩ := M.cut (M.succ n) (push w (push tags (push B (push M.empty (M.env n)))))
    (fun s => IsBlockCut M (s 1) (s 2) (s 3) (s 4) (s 5) (s 0)) (dIsBlockCut M 1 2 3 4 5 0)
  change ∀ i, M.mem i T ↔ M.mem i (M.succ n) ∧ IsBlockCut M w tags B M.empty n i at read
  have zT : M.mem M.empty T := (read _).mpr ⟨zero_in_succ hn,.inl rfl⟩
  have nT : M.mem n T := (read _).mpr ⟨(M.mem_succ n n).mpr (.inr rfl),.inr (.inl rfl)⟩
  have wω := M.laws.infinity.1.2 n hn
  have sub : M.sub T M.omega := fun x hx => M.omega_ord.1 _ wω _ ((read x).mp hx).1
  obtain ⟨cnt,cω,equiv⟩ := finite_of_le (sub_bound (fun x hx => ((read x).mp hx).1)) wω
  obtain ⟨H,ord,ltRead,transRel⟩ := ordinal_cut_order M.omega_ord sub
  obtain ⟨r,R,inj,surj,rank⟩ := IU16410.CentralPool.FiniteAxes.finite_sorted cω equiv ord transRel
  obtain ⟨g,G,_,onto,inverseRank⟩ := inverse R inj surj
  have rankBack (i) (hi : M.mem i cnt) : M.app r (M.app g i) = i := by
    obtain ⟨x,hx,e⟩ := surj i hi
    rw [← e,inverseRank _ hx]
  have inc (i j) (hi : M.mem i cnt) (hj : M.mem j cnt) :
      M.mem i j ↔ M.mem (M.app g i) (M.app g j) := by
    have l := (G.2 i hi).1
    have h := (G.2 j hj).1
    have h1 := (rank _ _ l h).symm
    rw [rankBack i hi,rankBack j hj] at h1
    exact h1.trans (ltRead _ _ l h)
  have cntNe : cnt ≠ M.empty := nonempty_set ((R.2 _ zT).1)
  rcases M.pred cnt cω with e|⟨k,kω,e⟩
  · exact (cntNe e).elim
  · subst cnt
    have zer : M.mem M.empty (M.succ k) := zero_in_succ kω
    have top : M.mem k (M.succ k) := (M.mem_succ _ _).mpr (.inr rfl)
    have start : M.app g M.empty = M.empty := by
      rcases M.omega_ord.2.2 _ _ (sub _ (G.2 _ zer).1) M.laws.infinity.1.1 with e|h|h
      · exact e
      · exact (M.laws.empty_spec _ h).elim
      · obtain ⟨i,hi,r⟩ := onto _ zT
        exact (M.laws.empty_spec _ ((inc i M.empty hi zer).mpr (r.symm ▸ h))).elim
    have finish : M.app g k = n := by
      obtain ⟨i,hi,e⟩ := onto n nT
      rcases (M.mem_succ _ _).mp hi with lt|eq
      · have big := e ▸ (inc i k hi top).mp lt
        have inRange := ((read (M.app g k)).mp (G.2 k top).1).1
        rcases (M.mem_succ _ _).mp inRange with small|eq
        · exact (not_self M n (M.omega_ord.2.1 _ hn _ small _ big)).elim
        · exact (not_self M n (eq ▸ big)).elim
      · exact eq ▸ e
    exact ⟨k,T,g,kω,read,G,onto,inc,start,finish⟩

/-- The two boundaries of each enumerated interval belong to the
canonical set, and there are no omitted cuts in between. -/
theorem adjacent_block_cuts {w tags B n k T g j : M.obj}
    (R : CanonicalBlockCuts M w tags B n k T g) (hj : M.mem j k) :
    M.mem (M.app g j) T ∧ M.mem (M.app g (M.succ j)) T ∧
    M.mem (M.app g j) (M.app g (M.succ j)) ∧
      ∀ t, M.mem (M.app g j) t → M.mem t (M.app g (M.succ j)) → ¬M.mem t T := by
  have jI := (M.mem_succ _ _).mpr (.inl hj)
  have jω := M.omega_ord.1 _ R.length _ hj
  have sjω := M.laws.infinity.1.2 j jω
  have sjI : M.mem (M.succ j) (M.succ k) := by
    rcases M.omega_ord.2.2 _ _ sjω R.length with e|h|h
    · exact (M.mem_succ _ _).mpr (.inr e)
    · exact (M.mem_succ _ _).mpr (.inl h)
    · rcases (M.mem_succ _ _).mp h with l|e
      · exact (not_self M k (M.omega_ord.2.1 _ R.length _ hj _ l)).elim
      · exact (not_self M j (e ▸ hj)).elim
  have self := (M.mem_succ j j).mpr (.inr rfl)
  refine ⟨(R.map.2 _ jI).1,(R.map.2 _ sjI).1,(R.order j (M.succ j) jI sjI).mp self,?_⟩
  intro t lo hi ht
  obtain ⟨i,ii,eq⟩ := R.onto t ht
  have l := (R.order j i jI ii).mpr (eq.symm ▸ lo)
  have h := (R.order i (M.succ j) ii sjI).mpr (eq.symm ▸ hi)
  rcases (M.mem_succ _ _).mp h with h|h
  · exact not_self M j (M.omega_ord.2.1 _ jω _ h _ l)
  · exact not_self M j (h ▸ l)

end IU16410.DouchaMixed
