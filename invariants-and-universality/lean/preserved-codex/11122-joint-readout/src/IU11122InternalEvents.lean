import IU11122GapCriterion

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

def Observed (V : ZFCModel.{0}) (X b : V.obj) (P : V.obj → Prop) :=
  ∃ a, V.mem a b ∧ ∀ z, V.mem z X → (V.mem z a ↔ P z)

def Enumerated (V : ZFCModel.{0}) (X : V.obj) :=
  ∃ e, V.Map e V.omega X ∧ V.Onto e V.omega X

theorem enumerate_nat (V : ZFCModel.{0}) : Enumerated V V.omega :=
  onto_of_small (V.refl_bound _) ⟨_,V.laws.infinity.1.1⟩

variable {P R : V.obj → Prop}

theorem obs_congr (h : Observed V X b P) (eq : ∀ z, V.mem z X → (P z ↔ R z)) :
    Observed V X b R := by
  obtain ⟨a,m,e⟩ := h
  exact ⟨a,m,fun z hz => (e z hz).trans (eq z hz)⟩

theorem obs_not (sig : Sigma V.toSets X b) (h : Observed V X b P) :
    Observed V X b (fun z => ¬ P z) := by
  obtain ⟨a,m,e⟩ := h
  obtain ⟨c,d⟩ := difference V.laws X a
  exact ⟨c,sig.2.2.1 _ _ _ sig.2.1 m d,fun z hz => (d z).trans
    ((and_iff_right hz).trans (not_congr (e z hz)))⟩

theorem obs_const (sig : Sigma V.toSets X b) (p : Prop) :
    Observed V X b (fun _ => p) := by
  by_cases h : p
  · exact ⟨X,sig.2.1,fun _ m => iff_of_true m h⟩
  have t : Observed V X b (fun _ => True) := ⟨X,sig.2.1,fun _ m => iff_of_true m trivial⟩
  exact obs_congr (obs_not sig t) (fun _ _ => iff_of_false (fun g => g trivial) h)

theorem obs_and (sig : Sigma V.toSets X b) (hp : Observed V X b P)
    (hr : Observed V X b R) : Observed V X b (fun z => P z ∧ R z) := by
  obtain ⟨a,ma,ea⟩ := hp
  obtain ⟨c,mc,ec⟩ := obs_not sig hr
  obtain ⟨d,hd⟩ := difference V.laws a c
  exact ⟨d,sig.2.2.1 _ _ _ ma mc hd,fun z hz => (hd z).trans
    (and_congr (ea z hz) ((not_congr (ec z hz)).trans not_not))⟩

theorem obs_or (sig : Sigma V.toSets X b) (hp : Observed V X b P)
    (hr : Observed V X b R) : Observed V X b (fun z => P z ∨ R z) :=
  obs_congr (obs_not sig (obs_and sig (obs_not sig hp) (obs_not sig hr)))
    (fun _ _ => (not_congr not_or.symm).trans not_not)

theorem obs_imp (sig : Sigma V.toSets X b) (p : Prop)
    (hr : Observed V X b R) : Observed V X b (fun z => p → R z) :=
  obs_congr (obs_or sig (obs_const sig (¬ p)) hr) (fun _ _ => imp_iff_not_or.symm)

/-- Quantification uses an actual internal sequence, obtained by separation
and choice of sets having the prescribed membership relation. -/
theorem obs_some (sig : Sigma V.toSets X b) (enum : Enumerated V Y)
    {rel : GroundRelation V} (dr : InternallyCodedRelation V rel) (env : Nat → V.obj)
    (h : ∀ i, V.mem i Y → Observed V X b (rel env i)) :
    Observed V X b (fun z => ∃ i, V.mem i Y ∧ rel env i z) := by
  obtain ⟨e,me,oe⟩ := enum
  obtain ⟨r,hr⟩ := V.relate V.omega b (push e (push X env)) (fun t =>
    ∃ i, V.atPair (t 2) (t 0) i ∧ ∀ z, V.mem z (t 3) →
      (V.mem z (t 1) ↔ rel (fun n => t (n+4)) i z)) (by
        apply D.some; apply D.both (D.atPair V 6 1 0); apply D.every
        apply D.imp (D.atom V 0 8); apply D.iff (D.atom V 0 3)
        exact dr (fun n => n+9) 1 0)
  obtain ⟨f,mf,sel⟩ := select hr (by
    intro n hn
    obtain ⟨a,ma,ha⟩ := h _ (me.2 _ hn).1
    exact ⟨a,ma,_,(me.2 _ hn).2,ha⟩)
  have spec (n) (hn : V.mem n V.omega) (z) (mz : V.mem z X) :
      V.mem z (V.app f n) ↔ rel env (V.app e n) z := by
    obtain ⟨i,ei,hi⟩ := sel n hn
    change V.atPair e n i at ei
    rw [map_at me ei]
    exact hi z mz
  obtain ⟨a,ma,un⟩ := union_event sig mf
  refine ⟨a,ma,fun z mz => (un z).trans ?_⟩
  constructor
  · rintro ⟨n,hn,m⟩
    exact ⟨_,(me.2 _ hn).1,(spec n hn z mz).mp m⟩
  rintro ⟨i,mi,hz⟩
  obtain ⟨n,mn,rfl⟩ := oe i mi
  exact ⟨n,mn,(spec n mn z mz).mpr hz⟩

theorem obs_all (sig : Sigma V.toSets X b) (enum : Enumerated V Y)
    {rel : GroundRelation V} (dr : InternallyCodedRelation V rel) (env : Nat → V.obj)
    (h : ∀ i, V.mem i Y → Observed V X b (rel env i)) :
    Observed V X b (fun z => ∀ i, V.mem i Y → rel env i z) := by
  have dn : InternallyCodedRelation V (fun s i z => ¬ rel s i z) :=
    fun idx i z => D.neg (dr idx i z)
  refine obs_congr (obs_not sig (obs_some sig enum dn env
    (fun i m => obs_not sig (h i m)))) ?_
  intro z _
  exact ⟨fun no i mi => Classical.byContradiction fun e => no ⟨i,mi,e⟩,
    fun all ⟨i,mi,ne⟩ => ne (all i mi)⟩

end
end IU11122
