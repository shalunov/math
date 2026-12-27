import IU225Tests
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Necessity
open IU225.Avoid IU225.Shuffle IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {A B : ListCode M} {a b c d E F H Z : M.obj} {q x y z i j : N M}

/-- Only a two-real computation problem. Does not involve blocks or RK. -/
def TwoReals (M : Model.{u}) :=
  ∀ u v : Real M, Full (fun r => ∀ t : Real M, TLe t (join u (row r 0)) →
    TLe t (join v (row r 1)) → TLe t u)

theorem relocate (h : TwoReals M) (u v : Real M) (ne : y ≠ z) :
    Full (fun r => ∀ t : Real M, TLe t (join u (row r y)) →
      TLe t (join v (row r z)) → TLe t u) := by
  let R := fun i j => ∃ k, (i = cp 0 k ∧ j = cp y k) ∨ (i = cp 1 k ∧ j = cp z k)
  have fn : ∀ i j k, R i j → R i k → j = k := by
    rintro _ _ _ ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ ⟨b,⟨e,rfl⟩|⟨e,rfl⟩⟩
    · rw [(cp_inj e).2]
    · exact (nz (cp_inj e).1.symm).elim
    · exact (nz (cp_inj e).1).elim
    · rw [(cp_inj e).2]
  have inj : ∀ i j k, R i k → R j k → i = j := by
    rintro _ _ _ ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ ⟨b,⟨rfl,e⟩|⟨rfl,e⟩⟩
    · rw [(cp_inj e).2]
    · exact (ne (cp_inj e).1).elim
    · exact (ne (cp_inj e).1.symm).elim
    · rw [(cp_inj e).2]
  obtain ⟨g,k,w⟩ := extendWire R (S (plus y z)) (by unfold R; fd) fn inj (by
    rintro _ _ _ ⟨a,⟨_,rfl⟩|⟨_,rfl⟩⟩ e
    · exact ne_of_lt (ltS.mpr (leP _ _)) (cp_inj e).1
    · exact ne_of_lt (ltS.mpr (leQ _ _)) (cp_inj e).1)
  refine transfer k ?_ (h u v)
  intro r s m
  have eq (i j : N M) (t : ∀ l, R (cp i l) (cp j l)) : row s i = row r j := by
    apply Real.by_mem; intro l
    rw [row_spec,row_spec]
    have d := m (cp i l)
    rw [w _ _ (t l)] at d; exact d.symm
  rw [eq 0 y (fun _ => ⟨_,.inl ⟨rfl,rfl⟩⟩),eq 1 z (fun _ => ⟨_,.inr ⟨rfl,rfl⟩⟩)]
  exact id

def Under (t : Real M) (d : M.obj) := ∀ w : Real M, d = degree w → TLe t w
theorem under_degree {t w : Real M} : Under t (degree w) ↔ TLe t w :=
  ⟨fun h => h w rfl,fun k _ e => k.trans (sameDegree e)⟩

theorem fixedTest (h : TwoReals M) (p : Pushes A B F) (q : N M) (t : Real M) :
    Full (Observe A B F (fun _ b => ∀ y, InRow B q y →
      Under t (get b y) → TLe t (B.baseAt q))) := by
  apply liftTest (P:=fun b => ∀ y, InRow B q y →
    Under t (get b y) → TLe t (B.baseAt q)) p
  · unfold Under InRow ListCode.baseAt; wfo
  · rintro b c ⟨g,u,e⟩ v y hy
    obtain ⟨i,hi,rfl⟩ := moveRow u hy
    rw [← e i hi.1]; exact v i hi
  let P := fun i r => TLe t (join (B.baseAt q) (row r (cp q i))) → TLe t (B.baseAt q)
  have a : Full (fun r => ∀ i, i < B.len q → P i r) := by
    apply finiteMeet P
    · unfold Full P ListCode.baseAt; fairD
    intro i _
    apply (relocate h (B.baseAt q) t (ne_of_lt (IU823FO.next (cp q i)))).mono
    exact fun _ u e => u _ e (join_l _ _)
  apply a.mono
  intro r v b u y hy
  obtain ⟨k,e⟩ := rowIndex hy
  have z := v _ k
  unfold P at z
  rw [e] at z
  rw [u.2 _ hy.1,sample,under_degree,hy.2]; exact z

def PairOK (u v : Real M) (y z : N M) (r : Real M) :=
  y ≠ z → ∀ t : Real M, TLe t (join u (row r y)) → TLe t (join v (row r z)) → TLe t u

theorem finitePairs (h : TwoReals M) (u v : Real M) (q w n m : N M) :
    Full (fun r => ∀ i, i < n → ∀ j, j < m → PairOK u v (cp q i) (cp w j) r) := by
  apply finiteMeet (fun i r => ∀ j, j < m → PairOK u v (cp q i) (cp w j) r)
  · unfold Full PairOK; fairD
  intro i _
  apply finiteMeet (fun j => PairOK u v (cp q i) (cp w j))
  · unfold Full PairOK; fairD
  intro j _
  by_cases e : cp q i = cp w j
  · exact (always M).mono fun _ _ k => (k e).elim
  exact (relocate h u v e).mono fun _ p _ => p

def Separated (B : ListCode M) (q w : N M) (b : M.obj) :=
  ∀ y z, InRow B q y → InRow B w z → y ≠ z →
    ∀ t : Real M, Under t (get b y) → Under t (get b z) → TLe t (B.baseAt q)
theorem pairTest (h : TwoReals M) (p : Pushes A B F) (q w : N M) :
    Full (Observe A B F (fun _ => Separated B q w)) := by
  apply liftTest (P:=Separated B q w) p
  · unfold Separated Under InRow ListCode.baseAt; wfo
  · rintro b c ⟨g,u,e⟩ v y z hy hz ne
    obtain ⟨i,hi,rfl⟩ := moveRow u hy
    obtain ⟨j,hj,rfl⟩ := moveRow u hz
    rw [← e i hi.1,← e j hj.1]
    exact v i j hi hj (fun t => ne (congrArg g t))
  apply (finitePairs h (B.baseAt q) (B.baseAt w) q w (B.len q) (B.len w)).mono
  intro r v b u y z hy hz ne t
  obtain ⟨k,e⟩ := rowIndex hy
  obtain ⟨l,f⟩ := rowIndex hz
  have a := v _ k _ l
  rw [e,f] at a
  rw [u.2 _ hy.1,u.2 _ hz.1,sample,sample,hy.2,hz.2,under_degree,under_degree]
  exact a ne t

end IU225.Necessity
