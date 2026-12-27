import InternalLengthStage1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R T U p f P V x y z w m n L H : M.obj}

def twicePowSum (M : ZFCModel.{0}) (f P z w : M.obj) :=
  joinVal M f (pSum M f P z w) (pSum M f P z w)

/-- The particular failure of lower semicontinuity that a violation
    after passing to limit lengths would entail. Both rows are actual
    maps in M and both radii are actual fractions in M. -/
def BoundaryFailure (M : ZFCModel.{0}) (R f P X V : M.obj) :=
  ∃ L H z w, M.Map L X R ∧ M.Map H X R ∧ M.mem z R ∧ M.mem w R ∧
    CutLimit M V L z ∧ CutLimit M V H w ∧
    ∃ i j, Strict i j ∧ ¬M.mem (frac j) (twicePowSum M f P z w) ∧
      Large M V (fun Y => M.mem (frac i) (twicePowSum M f P (M.app L Y) (M.app H Y)))

theorem Exponent.failure (a : Exponent M Q R T U p f P) (v : MaxFIP M X V)
    (b : M.Map m X R) (c : M.Map n X R) (d : M.Map L X R) (e : M.Map H X R)
    (hx : M.mem x R) (hy : M.mem y R) (hz : M.mem z R) (hw : M.mem w R)
    (lx : CutLimit M V m x) (ly : CutLimit M V n y)
    (lz : CutLimit M V L z) (lw : CutLimit M V H w)
    (coord : ∀ i, M.mem i X → ClarksonCuts M f P (M.app m i) (M.app n i)
      (M.app L i) (M.app H i))
    (bad : ¬ClarksonCuts M f P x y z w) : BoundaryFailure M R f P X V := by
  have k : ∃ t, M.mem t (pSum M f P x y) ∧ ¬M.mem t (twicePowSum M f P z w) := by
    apply Classical.byContradiction
    intro u
    exact bad (fun t h => Classical.byContradiction (fun j => u ⟨t,h,j⟩))
  obtain ⟨t,h,j⟩ := k
  have s := (a.line _).mp (a.sum_mem hx hy)
  obtain ⟨r,rfl⟩ := (a.fractions _).mp (s.sub _ h)
  obtain ⟨i,lt,g⟩ := s.round r h
  obtain ⟨D,u,l⟩ := a.high_sum v b lx hx c ly hy g
  exact ⟨L,H,z,w,d,e,hz,hw,lz,lw,i,r,lt,j,D,u,fun _ h' =>
    coord _ (v.sub u _ h') _ (l _ h')⟩

variable (G : GroupCode M)

def MidpointLaw (d f P σ a : M.obj) :=
  ∀ x y, M.mem x G.carrier → M.mem y G.carrier → MidpointTest G d f P σ a x y

theorem pull_midpoints {E : GroupCode M} {d σ θ h a o : M.obj}
    (t : MidpointLaw E o f P θ a) (c : LinearCopy G E R σ θ d o h)
    (src : Action G R σ) (ha : M.mem a R) : MidpointLaw G d f P σ a :=
  fun _ _ hx hy => (c.midpoint G E src ha hx hy f P).mp
    (t _ _ (c.embedding.1.1.2 _ hx).1 (c.embedding.1.1.2 _ hy).1)

end IU1796.History
