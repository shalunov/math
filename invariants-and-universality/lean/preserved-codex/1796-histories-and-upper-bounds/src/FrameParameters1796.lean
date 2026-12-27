import FrameSemantics1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {V F N W U H C D E p q i S b : M.obj}

def Reads (M : ZFCModel.{0}) (b p i : M.obj) :=
  ∀ z Y a x y, M.atPair b i z → M.atPair p Y a → M.atPair a i x → M.atPair Y z y → x = y

theorem FrameModel.read_iff (m : FrameModel M X V F N W U H) (hp : M.mem p H)
    (mb : M.Map b M.omega N) (hi : M.mem i M.omega) :
    Reads M b p i ↔ ∀ Y, M.mem Y W → M.app (M.app p Y) i = M.app Y (M.app b i) := by
  have a := m.frame _ hp
  have c := m.witness.calculus
  constructor
  · intro h Y hy
    exact h _ _ _ _ _ (mb.2 _ hi).2 (a.2 _ hy).2 (((c.space _).mp (a.2 _ hy).1).2 _ hi).2
      (((m.witness.space _).mp hy).2 _ (mb.2 _ hi).1).2
  · intro h z Y u x y v l e t
    have hy := (pair_domain a l).1
    have my' := (m.witness.space _).mp hy
    have n := (c.space _).mp (pair_domain a l).2
    have r := h Y hy
    rw [map_at a l,map_at n e,map_at mb v,map_at my' t] at r
    exact r

theorem FrameModel.pack (m : FrameModel M X V F N W U H)
    (mb : M.Map b M.omega N) (fin : FiniteSet M S) (s : M.sub S M.omega) :
    ∃ p, M.mem p H ∧ ∀ i, M.mem i S →
      ∀ Y, M.mem Y W → M.app (M.app p Y) i = M.app Y (M.app b i) := by
  obtain ⟨T,t⟩ := M.relate S H (M.env b) (fun a => Reads M (a 2) (a 1) (a 0))
    (by unfold Reads; sets16410)
  change M.Rel S H T (fun i p => Reads M b p i) at t
  obtain ⟨u,hu,_⟩ := m.columns _ (mb.2 _ M.laws.infinity.1.1).1
  have cal := m.witness.calculus
  obtain ⟨p,hp,a⟩ := finite_tests fin t ⟨u,hu⟩ (by
    intro i q hi hq
    have k := s _ hi
    obtain ⟨f,hf,l⟩ := m.columns _ (mb.2 _ k).1
    obtain ⟨r,hr,d⟩ := m.closed _ _ _ _ _ cal.top k k hq hf
    have mq := m.frame _ hq
    have mf := m.frame _ hf
    have mr := m.frame _ hr
    have row := (row_fill_iff mq mf mr).mp d
    have eq : Reads M b r i := by
      apply (m.read_iff hr mb k).mpr
      intro Y hy
      have a := (cal.space _).mp (mf.2 _ hy).1
      have v := (cal.space _).mp (mr.2 _ hy).1
      exact ((row _ hy).2.1 rfl _ _ (a.2 _ k).2 (v.2 _ k).2).symm.trans
        ((column_iff cal m.witness.space (mb.2 _ k).1 mf).mp l Y hy _ k)
    refine ⟨r,hr,eq,?_⟩
    intro j hj b'
    by_cases e : j = i
    · exact e.symm ▸ eq
    have j' := s _ hj
    apply (m.read_iff hr mb j').mpr
    intro Y hy
    have old := (m.read_iff hq mb j').mp b' _ hy
    have a := (cal.space _).mp (mq.2 _ hy).1
    have v := (cal.space _).mp (mr.2 _ hy).1
    exact ((except_iff a v _).mp (row _ hy).1 _ j' e).symm.trans old)
  exact ⟨p,hp,fun _ hi => (m.read_iff hp mb (s _ hi)).mp (a _ hi)⟩

def Supported (M : ZFCModel.{0}) (V S C : M.obj) :=
  ∀ x y, M.mem x V → M.mem y V →
    (∀ i, M.mem i S → M.app x i = M.app y i) → (M.mem x C ↔ M.mem y C)

theorem FrameModel.evaluate (m : FrameModel M X V F N W U H) (hp : M.mem p H)
    (mb : M.Map b M.omega N) (hc : M.mem C F) (s : M.sub S M.omega)
    (c : Supported M V S C) (e : ∀ i, M.mem i S →
      ∀ Y, M.mem Y W → M.app (M.app p Y) i = M.app Y (M.app b i)) :
    TrueAt M U p C ↔ Large M U (fun Y => Holds M Y b C) := by
  have v := m.witness
  have cal := v.calculus
  have hit (Y) (hy : M.mem Y W) : M.mem (M.app p Y) C ↔ Holds M Y b C := by
    have a := (v.space _).mp hy
    obtain ⟨r,h,g⟩ := post mb a
    exact (c _ _ ((m.frame _ hp).2 _ hy).1 ((cal.space _).mpr h)
      (fun i hi => (e i hi Y hy).trans (g _ (s _ hi)).symm)).trans
      (holds_iff cal.semantics hc a mb h ((subst_iff a mb h).mpr g)).symm
  constructor
  · rintro ⟨A,ha,u⟩
    exact ⟨A,ha,fun _ h => (hit _ (v.ultra.sub ha _ h)).mp (u _ h)⟩
  · rintro ⟨A,ha,u⟩
    exact ⟨A,ha,fun _ h => (hit _ (v.ultra.sub ha _ h)).mpr (u _ h)⟩

end IU1796.History
