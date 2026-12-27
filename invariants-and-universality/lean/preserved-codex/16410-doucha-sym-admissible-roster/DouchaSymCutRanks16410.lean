import DouchaSymChildGeometry16410

/-! Actual finite counts of the selected ranks before each original cut.
An omitted interval does not change the count, while a selected row
moves exactly one rank, without external enumeration. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 49000000
set_option maxRecDepth 17000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

def RawCountCut (M : ZFCModel.{0}) (ranks m top k u : M.obj) : Prop :=
  M.mem u top ∧ ∀ j i, M.mem j m → M.atPair ranks j i →
    ((M.mem j u → M.mem i k) ∧ (M.mem i k → M.mem j u))

theorem dRawCountCut (M : ZFCModel.{0}) (ranks m top k u : Nat) :
    M.D (fun e => RawCountCut M (e ranks) (e m) (e top) (e k) (e u)) := by
  unfold RawCountCut
  repeat first | apply D.both | apply D.every | apply D.imp | apply D.atom | apply D.atPair

def CountCut (M : ZFCModel.{0}) (ranks m k u : M.obj) : Prop :=
  M.mem u (M.succ m) ∧ ∀ j, M.mem j m → (M.mem j u ↔ M.mem (M.app ranks j) k)

theorem raw_count_cut_iff {ranks m A k u : M.obj}
    (R : M.Map ranks m A) :
    RawCountCut M ranks m (M.succ m) k u ↔ CountCut M ranks m k u := by
  constructor
  · rintro ⟨uM,h⟩
    exact ⟨uM,fun j jm => ⟨(h _ _ jm (R.2 _ jm).2).1,(h _ _ jm (R.2 _ jm).2).2⟩⟩
  · rintro ⟨uM,h⟩
    exact ⟨uM,fun j i jm ri => (map_at R ri) ▸ ⟨(h j jm).mp,(h j jm).mpr⟩⟩

private theorem equal_count_cut {ranks m j k a b : M.obj}
    (hm : M.mem m M.omega)
    (ac : CountCut M ranks m j a) (bc : CountCut M ranks m k b)
    (same : ∀ s, M.mem s m → (M.mem (M.app ranks s) j ↔ M.mem (M.app ranks s) k)) : a = b := by
  have mw := M.laws.infinity.1.2 _ hm
  have aw := M.omega_ord.1 _ mw _ ac.1
  have bw := M.omega_ord.1 _ mw _ bc.1
  rcases M.omega_ord.2.2 _ _ aw bw with eq|lt|gt
  · exact eq
  · have aM := collapse_cut_below hm bc.1 lt
    exact (not_self M _ ((ac.2 a aM).mpr ((same a aM).mpr ((bc.2 a aM).mp lt)))).elim
  · have bM := collapse_cut_below hm ac.1 gt
    exact (not_self M _ ((bc.2 b bM).mpr ((same b bM).mp ((ac.2 b bM).mp gt)))).elim

theorem count_cut_exists {ranks m A k : M.obj}
    (hm : M.mem m M.omega) (kw : M.mem k M.omega) (R : M.Map ranks m A)
    (forward : ∀ i j, M.mem i m → M.mem j m → M.mem i j → M.mem (M.app ranks i) (M.app ranks j)) :
    ∃ u, CountCut M ranks m k u := by
  classical
  obtain ⟨D,rd⟩ := M.cut m (push ranks (M.env k))
    (fun e => ∃ x, M.atPair (e 1) (e 0) x ∧ ¬M.mem x (e 2)) (by sets16410)
  change ∀ j, M.mem j D ↔ M.mem j m ∧ ∃ x, M.atPair ranks j x ∧ ¬M.mem x k at rd
  have read (j : M.obj) : M.mem j D ↔ M.mem j m ∧ ¬M.mem (M.app ranks j) k := by
    rw [rd j]
    constructor
    · rintro ⟨jm,x,rx,bad⟩
      exact ⟨jm,fun h => bad (map_at R rx ▸ h)⟩
    · exact fun ⟨jm,bad⟩ => ⟨jm,_,(R.2 _ jm).2,bad⟩
  by_cases hs : ∃ x, M.mem x D
  · obtain ⟨a,ad,H⟩ := M.laws.foundation D (by obtain ⟨_,h⟩ := hs; exact nonempty_set h)
    obtain ⟨am,fail⟩ := (read a).mp ad
    refine ⟨a,(M.mem_succ _ _).mpr (.inl am),?_⟩
    intro j jm
    refine ⟨fun ja => Classical.byContradiction (fun yes => H _ ja ((read j).mpr ⟨jm,yes⟩)),?_⟩
    intro jrank
    rcases M.omega_ord.2.2 _ _ (M.omega_ord.1 _ hm _ jm) (M.omega_ord.1 _ hm _ am) with eq|lt|gt
    · exact (fail (eq ▸ jrank)).elim
    · exact lt
    · exact (fail (M.omega_ord.2.1 _ kw _ jrank _ (forward a j am jm gt))).elim
  · exact ⟨m,(M.mem_succ _ _).mpr (.inr rfl),fun j jm =>
      ⟨fun _ => Classical.byContradiction (fun bad => hs ⟨j,(read j).mpr ⟨jm,bad⟩⟩),fun _ => jm⟩⟩

theorem count_cut_graph {n ranks m A : M.obj} (hn : M.mem n M.omega)
    (hm : M.mem m M.omega) (R : M.Map ranks m A)
    (forward : ∀ i j, M.mem i m → M.mem j m → M.mem i j → M.mem (M.app ranks i) (M.app ranks j)) :
    ∃ C, M.Map C (M.succ n) (M.succ m) ∧
      ∀ k, M.mem k (M.succ n) → CountCut M ranks m k (M.app C k) := by
  obtain ⟨C,H⟩ := M.relate (M.succ n) (M.succ m) (push ranks (push m (M.env (M.succ m))))
    (fun e => RawCountCut M (e 2) (e 3) (e 4) (e 0) (e 1)) (dRawCountCut M 5 6 7 0 1)
  change M.Rel (M.succ n) (M.succ m) C (RawCountCut M ranks m (M.succ m)) at H
  obtain ⟨F,read⟩ := H.map (fun k hk => by
    have kw := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ hk
    obtain ⟨u,cut⟩ := count_cut_exists hm kw R forward
    refine ⟨u,cut.1,(raw_count_cut_iff R).mpr cut,fun v _ h => ?_⟩
    exact equal_count_cut hm ((raw_count_cut_iff R).mp h) cut (fun _ _ => Iff.rfl))
  exact ⟨C,F,fun k hk => (raw_count_cut_iff R).mp (read _ hk)⟩

theorem no_selected_in_cut {A ranks m a b ca cb : M.obj}
    (hm : M.mem m M.omega) (bw : M.mem b M.omega)
    (R : M.Map ranks m A) (aLe : CutLE M a b)
    (ac : CountCut M ranks m a ca) (bc : CountCut M ranks m b cb)
    (no : ∀ i, M.mem i b → ¬M.mem i a → ¬M.mem i A) : ca = cb := by
  apply equal_count_cut hm ac bc
  intro j hj
  refine ⟨fun h => aLe.elim (fun eq => eq ▸ h) (fun lt => M.omega_ord.2.1 _ bw _ lt _ h),?_⟩
  exact fun h => Classical.byContradiction (fun bad => no _ h bad (R.2 _ hj).1)

theorem count_cut_at_start {A ranks m a u : M.obj}
    (hm : M.mem m M.omega) (R : M.Map ranks m A) (c : CountCut M ranks m a u)
    (no : ∀ i, M.mem i A → ¬M.mem i a) : u = M.empty := by
  have zeroCut : CountCut M ranks m a M.empty :=
    ⟨collapse_zero_bound hm,fun j jm => ⟨fun bad => (M.laws.empty_spec _ bad).elim,
      fun bad => (no _ (R.2 _ jm).1 bad).elim⟩⟩
  exact equal_count_cut hm c zeroCut (fun _ _ => Iff.rfl)

theorem count_cut_at_end {A ranks m a u : M.obj}
    (hm : M.mem m M.omega) (R : M.Map ranks m A) (c : CountCut M ranks m a u)
    (all : ∀ i, M.mem i A → M.mem i a) : u = m := by
  have endCut : CountCut M ranks m a m :=
    ⟨(M.mem_succ _ _).mpr (.inr rfl),fun j jm => ⟨fun j' => all _ (R.2 _ j').1,fun _ => jm⟩⟩
  exact equal_count_cut hm c endCut (fun _ _ => Iff.rfl)

theorem count_cut_advance {A ranks m k u v : M.obj}
    (hm : M.mem m M.omega) (I : M.Map ranks m A) (onto : M.Onto ranks m A)
    (rank : ∀ i j, M.mem i m → M.mem j m → (M.mem i j ↔ M.mem (M.app ranks i) (M.app ranks j)))
    (c : CountCut M ranks m k u) (s : CountCut M ranks m (M.succ k) v) :
    (M.mem k A → M.mem u m ∧ M.app ranks u = k ∧ v = M.succ u) ∧
    (¬M.mem k A → v = u) := by
  constructor
  · intro active
    obtain ⟨i,im,ie⟩ := onto k active
    have rw (j : M.obj) (jm : M.mem j m) : M.mem j i ↔ M.mem (M.app ranks j) k :=
      ie ▸ rank j i jm im
    have same : u = i := equal_count_cut hm c
      ⟨(M.mem_succ _ _).mpr (.inl im),rw⟩ (fun _ _ => Iff.rfl)
    have cw : CountCut M ranks m (M.succ k) (M.succ i) := by
      refine ⟨budget_succ_in_prefix hm im,?_⟩
      intro j jm
      refine ⟨?_,?_⟩
      · intro jI
        exact (M.mem_succ _ _).mpr (((M.mem_succ _ _).mp jI).imp (rw j jm).mp (fun (e : j = i) => e.symm ▸ ie))
      · intro jk
        apply (M.mem_succ _ _).mpr
        rcases (M.mem_succ _ _).mp jk with lt|eq
        · exact .inl ((rw j jm).mpr lt)
        · have je : M.app ranks j = M.app ranks i := eq.trans ie.symm
          rcases M.omega_ord.2.2 _ _ (M.omega_ord.1 _ hm _ jm) (M.omega_ord.1 _ hm _ im) with e|l|r
          · exact .inr e
          · exact (not_self M _ (je ▸ (rank j i jm im).mp l)).elim
          · exact (not_self M _ (je ▸ (rank i j im jm).mp r)).elim
    exact ⟨same.symm ▸ im, same.symm ▸ ie,
      (equal_count_cut hm s cw (fun _ _ => Iff.rfl)).trans (congrArg M.succ same.symm)⟩
  · intro notA
    exact equal_count_cut hm s c (fun j jm =>
      ⟨fun h => ((M.mem_succ _ _).mp h).elim id
        (fun e => (notA (e ▸ (I.2 _ jm).1)).elim),fun h => (M.mem_succ _ _).mpr (.inl h)⟩)

end IU16410.DouchaMixed
