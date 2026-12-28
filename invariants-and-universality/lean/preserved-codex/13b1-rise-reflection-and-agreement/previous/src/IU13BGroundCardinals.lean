import IU13BGroundRanks

namespace IU13B1.Ground
open IU16410 IU16410.ZFCModel IU13B1.Large
variable {M : ZFCModel.{0}}
set_option maxHeartbeats 1300000

def Cof (M : ZFCModel.{0}) (d k : M.obj) :=
  ∃ f, M.Map f d k ∧ ∀ x, M.mem x k →
    ∃ i, M.mem i d ∧ (x = M.app f i ∨ M.mem x (M.app f i))

def CofRel (M : ZFCModel.{0}) (d k : M.obj) :=
  ∃ f, M.Map f d k ∧ ∀ x, M.mem x k →
    ∃ i y, M.mem i d ∧ M.atPair f i y ∧ (x = y ∨ M.mem x y)

theorem cof_iff (d k : M.obj) : CofRel M d k ↔ Cof M d k := by
  constructor
  · rintro ⟨f,m,c⟩
    refine ⟨f,m,fun x h => ?_⟩
    obtain ⟨i,y,p,q,t⟩ := c x h
    exact ⟨i,p,by rwa [map_at m q]⟩
  rintro ⟨f,m,c⟩
  refine ⟨f,m,fun x h => ?_⟩
  obtain ⟨i,p,t⟩ := c x h
  exact ⟨i,_,p,(m.2 _ p).2,t⟩

theorem bCof (M : ZFCModel.{0}) (i j : ℕ) :
    Both M (fun s => Cof M (s i) (s j))
      (fun s => Cof (hull M) (s i) (s j)) := by
  have e : Both M (fun s => CofRel M (s i) (s j))
      (fun s => CofRel (hull M) (s i) (s j)) := by
    unfold CofRel
    b1hull
  exact e.congr (fun _ => cof_iff ..) (fun _ => cof_iff ..)


theorem bRegularity (M : ZFCModel.{0}) (i : ℕ) :
    Both M (fun s => M.Cofinality (s i) (s i))
      (fun s => (hull M).Cofinality (s i) (s i)) := by
  unfold Sets.Cofinality
  repeat first | apply bCof | apply Both.cardinal | apply Both.atom | apply Both.neg |
    apply Both.conj | apply Both.imp | apply Both.every


theorem bPower (M : ZFCModel.{0}) (i j : ℕ) :
    Both M (fun s => (s i) = M.power (s j))
      (fun s => (s i) = (hull M).power (s j)) := by
  have h : Both M (fun s => ∀ x, M.mem x (s i) ↔ M.sub x (s j))
      (fun s => ∀ x, (hull M).mem x (s i) ↔ (hull M).sub x (s j)) := by b1hull
  have test (N : ZFCModel.{0}) (a b : N.obj) :
      (∀ x, N.mem x a ↔ N.sub x b) ↔ a = N.power b :=
    ⟨fun p => N.laws.ext _ _ (fun x => (p x).trans (N.laws.power_spec b x).symm),
     fun p => p.symm ▸ N.laws.power_spec b⟩
  exact h.congr (fun _ => test M _ _) (fun _ => test (hull M) _ _)


theorem bSmall (M : ZFCModel.{0}) (k a : ℕ) :
    Both M (fun s => Small M (s k) (s a))
      (fun s => Small (hull M) (s k) (s a)) := by
  unfold IU13B1.Large.Small Sets.AtMost
  repeat first | apply Both.inject | apply Both.atom | apply Both.conj | apply Both.some


def InaccRel (M : ZFCModel.{0}) (o k : M.obj) :=
  M.Card k ∧ M.mem o k ∧ M.Cofinality k k ∧
  ∀ a, M.mem a k → ∃ b, b = M.power a ∧ Small M k b

theorem inacc_iff (k : M.obj) : InaccRel M M.omega k ↔ Inaccessible M k := by
  simp only [InaccRel,Inaccessible,exists_eq_left]

theorem bInacc (M : ZFCModel.{0}) (o k : ℕ) :
    Both M (fun s => InaccRel M (s o) (s k))
      (fun s => InaccRel (hull M) (s o) (s k)) := by
  unfold InaccRel
  repeat first | apply bSmall | apply bPower | apply bRegularity | apply Both.cardinal |
    apply Both.atom | apply Both.conj | apply Both.some | apply Both.imp | apply Both.every


def WoodRel (M : ZFCModel.{0}) (o δ : M.obj) :=
  InaccRel M o δ ∧ ∃ H X, LevelsRel M δ H ∧ M.atPair H δ X ∧
    ∀ A, M.sub A X → ∃ κ, M.mem κ δ ∧ M.Card κ ∧ M.mem o κ ∧
      ∀ l, M.mem κ l → M.mem l δ → StrongRel M o δ A κ l

theorem wood_iff (δ : M.obj) : WoodRel M M.omega δ ↔ Woodin M δ := by
  constructor
  · rintro ⟨b,H,X,h,p,f⟩
    have c := (inacc_iff _).mp b
    have v := (levels_iff c.1.1).mp h
    obtain ⟨_,m⟩ := v.1
    refine ⟨c,H,v,?_⟩
    rw [map_at m p]
    intro A a
    obtain ⟨k,x,y,z,t⟩ := f A a
    exact ⟨_,x,y,z,fun _ u l => (strong_iff l).mp (t _ u l)⟩
  rintro ⟨b,H,v,f⟩
  obtain ⟨_,m⟩ := v.1
  refine ⟨(inacc_iff _).mpr b,H,_,(levels_iff b.1.1).mpr v,(m.2 _ (at_top M δ)).2,?_⟩
  intro A a
  obtain ⟨k,x,y,z,t⟩ := f A a
  exact ⟨_,x,y,z,fun _ u l => (strong_iff l).mpr (t _ u l)⟩

theorem bWood (M : ZFCModel.{0}) (o k : ℕ) :
    Both M (fun s => WoodRel M (s o) (s k))
      (fun s => WoodRel (hull M) (s o) (s k)) := by
  unfold WoodRel
  repeat first | apply bInacc | apply bLevels | apply bStrength | apply Both.cardinal |
    apply Both.atom | apply Both.pair | apply Both.subset | apply Both.conj | apply Both.some |
    apply Both.imp | apply Both.every



end IU13B1.Ground
