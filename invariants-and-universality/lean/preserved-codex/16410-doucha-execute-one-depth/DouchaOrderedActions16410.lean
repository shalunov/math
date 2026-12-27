import DouchaRawSweepState16410

/-! Actual model-set action order for one depth. A strict split puts
increasing right actions before decreasing left actions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 43000000
set_option maxRecDepth 15000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

/-- Greatest element of an actual internally bounded nonempty set of
model naturals, via the least strict natural upper bound. -/
theorem greatest_bounded_natural {A n : M.obj} (hn : M.mem n M.omega)
    (sub : M.sub A n) (non : ∃ x, M.mem x A) :
    ∃ m, M.mem m A ∧ ∀ i, M.mem i A → CutLE M i m := by
  classical
  obtain ⟨C,H⟩ := M.cut (M.succ n) (M.env A)
    (fun e => ∀ i, M.mem i (e 1) → M.mem i (e 0)) (by sets16410)
  change ∀ z, M.mem z C ↔ M.mem z (M.succ n) ∧ ∀ i, M.mem i A → M.mem i z at H
  have nC := (H n).mpr ⟨(M.mem_succ _ _).mpr (.inr rfl),sub⟩
  obtain ⟨b,bC,least⟩ := M.laws.foundation C (nonempty_set nC)
  obtain ⟨btop,above⟩ := (H b).mp bC
  have bw := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ btop
  obtain ⟨x,xA⟩ := non
  obtain ⟨m,mw,eq⟩ := (M.pred b bw).resolve_left (nonempty_set (above x xA))
  have mb : M.mem m b := eq.symm ▸ (M.mem_succ _ _).mpr (.inr rfl)
  have mTop := (M.mem_succ _ _).mpr (.inl (collapse_cut_below hn btop mb))
  have mA : M.mem m A := by
    apply Classical.byContradiction
    intro bad
    have bound (i : M.obj) (ia : M.mem i A) : M.mem i m :=
      ((M.mem_succ _ _).mp (eq ▸ above i ia)).elim id (fun e => (bad (e ▸ ia)).elim)
    exact least m mb ((H m).mpr ⟨mTop,bound⟩)
  exact ⟨m,mA,fun i ai => ((M.mem_succ _ _).mp (eq ▸ above i ai)).elim Or.inr Or.inl⟩

/-- Put right-moving ranks first in natural order; then put left-moving
ranks in reverse natural order. -/
def BeforeAction (M : ZFCModel.{0}) (rights i j : M.obj) : Prop :=
  (M.mem i rights ∧ (¬M.mem j rights ∨ M.mem i j)) ∨
    (¬M.mem i rights ∧ ¬M.mem j rights ∧ M.mem j i)

theorem dBeforeAction (M : ZFCModel.{0}) (rights i j : Nat) :
    M.D (fun e => BeforeAction M (e rights) (e i) (e j)) := by
  unfold BeforeAction
  repeat first | apply D.atom | apply D.both | apply D.either | apply D.neg

private theorem action_well_order {A rights n : M.obj} (hn : M.mem n M.omega) (sub : M.sub A n) :
    ∃ lt, M.WellOrder A lt ∧
      (∀ i j, M.mem i A → M.mem j A → (M.atPair lt i j ↔ BeforeAction M rights i j)) ∧
      (∀ i j k, M.mem i A → M.mem j A → M.mem k A → M.atPair lt i j → M.atPair lt j k → M.atPair lt i k) := by
  classical
  obtain ⟨lt,H⟩ := M.relate A A (M.env rights)
    (fun e => BeforeAction M (e 2) (e 0) (e 1)) (dBeforeAction M 5 0 1)
  change M.Rel A A lt (BeforeAction M rights) at H
  have red (i j : M.obj) (ii : M.mem i A) (jj : M.mem j A) := H.2 i j ii jj
  have nw (i : M.obj) (ii : M.mem i A) := M.omega_ord.1 _ hn _ (sub i ii)
  have triangle (i j k : M.obj) (ii : M.mem i A) (jj : M.mem j A) (kk : M.mem k A)
      (p : BeforeAction M rights i j) (q : BeforeAction M rights j k) : BeforeAction M rights i k := by
    rcases p with ⟨iR,jx⟩|⟨ni,nj,ji⟩
    · rcases q with ⟨jR,kx⟩|⟨_,nk,_⟩
      · rcases jx with nj|ij
        · exact (nj jR).elim
        · exact .inl ⟨iR,kx.imp id (fun jk => M.omega_ord.2.1 _ (nw k kk) _ jk _ ij)⟩
      · exact .inl ⟨iR,.inl nk⟩
    · rcases q with ⟨jr,_⟩|⟨_,nk,kj⟩
      · exact (nj jr).elim
      · exact .inr ⟨ni,nk,M.omega_ord.2.1 _ (nw i ii) _ ji _ kj⟩
  refine ⟨lt,⟨?_,?_,?_⟩,red,fun i j k ii jj kk a b =>
    (red _ _ ii kk).mpr (triangle i j k ii jj kk ((red _ _ ii jj).mp a) ((red _ _ jj kk).mp b))⟩
  · intro i j ii jj
    rw [red _ _ ii jj,red _ _ jj ii]
    by_cases ir : M.mem i rights
    · by_cases jr : M.mem j rights
      · rcases M.omega_ord.2.2 _ _ (nw i ii) (nw j jj) with eq|ij|ji
        · exact .inl eq
        · exact .inr (.inl (.inl ⟨ir,.inr ij⟩))
        · exact .inr (.inr (.inl ⟨jr,.inr ji⟩))
      · exact .inr (.inl (.inl ⟨ir,.inl jr⟩))
    · by_cases jr : M.mem j rights
      · exact .inr (.inr (.inl ⟨jr,.inl ir⟩))
      · rcases M.omega_ord.2.2 _ _ (nw i ii) (nw j jj) with eq|ij|ji
        · exact .inl eq
        · exact .inr (.inr (.inr ⟨jr,ir,ij⟩))
        · exact .inr (.inl (.inr ⟨ir,jr,ji⟩))
  · intro i ii e
    rcases (red _ _ ii ii).mp e with ⟨r,n|l⟩|⟨_,_,l⟩
    · exact n r
    · exact not_self M _ l
    · exact not_self M _ l
  · intro B bA bNon
    by_cases hasR : ∃ i, M.mem i B ∧ M.mem i rights
    · obtain ⟨C,HC⟩ := M.cut B (M.env rights) (fun e => M.mem (e 0) (e 1)) (by sets16410)
      change ∀ i, M.mem i C ↔ M.mem i B ∧ M.mem i rights at HC
      obtain ⟨x,hx⟩ := hasR
      obtain ⟨z,hz,least⟩ := M.laws.foundation C (nonempty_set ((HC x).mpr hx))
      have zB := (HC _).mp hz
      refine ⟨z,zB.1,fun y yb b => ?_⟩
      rcases (red _ _ (bA _ yb) (bA _ zB.1)).mp b with ⟨yr,nz|yz⟩|⟨_,nz,_⟩
      · exact nz zB.2
      · exact least y yz ((HC _).mpr ⟨yb,yr⟩)
      · exact nz zB.2
    · obtain ⟨z,zB,largest⟩ := greatest_bounded_natural hn (fun i h => sub i (bA i h)) bNon
      refine ⟨z,zB,fun y yb b => ?_⟩
      rcases (red _ _ (bA _ yb) (bA _ zB)).mp b with ⟨yr,_⟩|⟨_,_,zy⟩
      · exact hasR ⟨y,yb,yr⟩
      · exact (largest y yb).elim (fun e => not_self M _ (e ▸ zy))
          (fun yz => not_self M _ (M.omega_ord.2.1 _ (nw z (bA _ zB)) _ yz _ zy))

structure ActionRoster (M : ZFCModel.{0}) (active rights count f : M.obj) : Prop where
  length : M.mem count M.omega
  map : M.Map f count active
  onto : M.Onto f count active
  order : ∀ i j, M.mem i count → M.mem j count →
    (M.mem i j ↔ BeforeAction M rights (M.app f i) (M.app f j))

/-- Actual ranked action map. This covers each selected action once,
even when the internal count is externally nonstandard. -/
theorem sorted_action_roster {A rights n : M.obj} (hn : M.mem n M.omega)
    (sub : M.sub A n) : ∃ count f, ActionRoster M A rights count f := by
  obtain ⟨len,lw,card⟩ := finite_of_le (sub_bound sub) hn
  obtain ⟨lt,H,read,tr⟩ := action_well_order (rights:=rights) hn sub
  obtain ⟨r,R,inj,onto,order⟩ := IU16410.CentralPool.FiniteAxes.finite_sorted lw card H tr
  obtain ⟨f,F,_,O,back⟩ := inverse R inj onto
  have recover (i : M.obj) (hi : M.mem i len) : M.app r (M.app f i) = i := by
    obtain ⟨z,hz,rel⟩ := onto i hi
    rw [← rel,back _ hz]
  refine ⟨len,f,lw,F,O,?_⟩
  intro i j ii jj
  have ix := (F.2 _ ii).1
  have jx := (F.2 _ jj).1
  have y := (order _ _ ix jx).symm
  rw [recover _ ii,recover _ jj] at y
  exact y.trans (read _ _ ix jx)

end IU16410.DouchaMixed

