import IU11122BorelRays

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

def OutputRule (V : ZFCModel.{0}) (L ω Q o I g fallbackValue z x : V.obj) :=
  (Pass V L ω Q o z ∧ ∃ y, V.mem y I ∧ (∀ q, V.mem q y ↔ Lower V L ω Q z q) ∧
    V.atPair g y x) ∨ (¬ Pass V L ω Q o z ∧ x = fallbackValue)

theorem dOutputRule (V : ZFCModel.{0}) (L ω Q o I g fallbackValue z x : Nat) :
    V.D (fun s => OutputRule V (s L) (s ω) (s Q) (s o) (s I) (s g) (s fallbackValue) (s z) (s x)) := by
  unfold OutputRule
  repeat' first | apply dPass | apply dLower | apply D.atom | apply D.equal | apply D.atPair |
    apply D.both | apply D.either | apply D.neg | apply D.iff | apply D.every | apply D.some

theorem make_output (lx : Lexicon V J A L) (inp : Inputs V J X)
    (hQ : PositiveCodes V Q) (ho : UnitOne V.toSets o) (iso : SignedMaps V S I f g)
    (ma : V.mem a I) :
    ∃ E, V.Map E X S ∧ ∀ z, V.mem z X →
      OutputRule V L V.omega Q o I g (V.app g a) z (V.app E z) := by
  obtain ⟨R,hR⟩ := V.relate X S
    (push L (push V.omega (push Q (push o (push I (push g (V.env (V.app g a))))))))
    (fun s => OutputRule V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0) (s 1))
    (dOutputRule V 5 6 7 8 9 10 11 0 1)
  apply select hR
  intro z mz
  by_cases test : Pass V L V.omega Q o z
  · obtain ⟨y,hy⟩ := lower_set V L Q z
    have my := interval_normalized iso.interval (pass_limit lx inp mz hQ ho test hy).1
    exact ⟨_,(iso.inverse.2 _ my).1,.inl ⟨test,y,my,hy,(iso.inverse.2 _ my).2⟩⟩
  exact ⟨_,(iso.inverse.2 _ ma).1,.inr ⟨test,rfl⟩⟩

theorem observable_output (lx : Lexicon V J A L) (bp : BorelProduct V J X b)
    (en : Enumerated V Q) (iso : SignedMaps V S I f g)
    (run : ∀ z, V.mem z X → OutputRule V L V.omega Q o I g a z (V.app E z))
    (sq : SignedQ V s) :
    Observed V X b (fun z => V.mem s (V.app E z)) := by
  obtain ⟨q,hq⟩ := sq.rise
  have pass := obs_pass lx bp en o
  have sig := bp.2.1
  refine obs_congr (obs_or sig (obs_and sig pass (obs_lower lx bp en q))
    (obs_and sig (obs_not sig pass) (obs_const sig (V.mem s a)))) ?_
  intro z mz
  rcases run z mz with ⟨ok,y,my,hy,ex⟩|⟨no,eq⟩
  · have ps := iso.unscale y my
    rw [map_at iso.inverse ex] at ps
    rw [psi_test (normalized_interval iso.interval my) ps hq.bridge,hy]
    exact ⟨fun h => h.elim And.right (fun k => (k.1 ok).elim),fun h => .inl ⟨ok,h⟩⟩
  rw [eq]
  exact ⟨fun h => h.elim (fun k => (no k.1).elim) And.right,fun h => .inr ⟨no,h⟩⟩

/-- All naturals decode, including repetitions. The typed evaluator is
defined on the entire product, with signed zero outside the convergence
test for a limit strictly inside the unit interval. -/
structure JointReader (V : ZFCModel.{0}) (J L X b S c E : V.obj) : Prop where
  source : BorelProduct V J X b
  signed : ∀ x, V.mem x S ↔ SignedCut V x
  rays : Generated V.toSets S c (SignedRay V S)
  measurable : Meas V.toSets X b S c E
  reads : ∀ z, V.mem z X → ∀ y, Normalized V y → Tends V L z y → Psi V y (V.app E z)
  fallback : ∀ z, V.mem z X → (¬ ∃ y, Normalized V y ∧ Tends V L z y) → ZeroCut V (V.app E z)

theorem joint_reader (lx : Lexicon V J A L) :
    ∃ X b S c E, JointReader V J L X b S c E := by
  obtain ⟨X,b,bp⟩ := make_borel_product V J
  obtain ⟨Q,u,hQ,mu,ou⟩ := ratio_codes V
  obtain ⟨I,a,hi,ma,ha⟩ := make_interval V
  obtain ⟨S,f,g,iso⟩ := signed_maps hi
  obtain ⟨o,ho,_⟩ := hi
  obtain ⟨c,hc⟩ := signed_borel V S
  obtain ⟨E,me,run⟩ := make_output lx bp.1 (Q := Q) hQ ho iso ma
  have meas := meas_signed bp.2.1 hc iso.signed me (fun s sq =>
    observable_output lx bp ⟨u,mu,ou⟩ iso run sq)
  refine ⟨X,b,S,c,E,bp,iso.signed,hc,meas,?_,?_⟩
  · intro z mz y cy conv
    obtain ⟨ok,test⟩ := limit_pass lx bp.1 mz (Q := Q) hQ ho cy conv
    obtain ⟨_,w,mw,hw,ex⟩ := (run _ mz).resolve_right (fun no => no.1 ok)
    have eq := V.laws.ext y w (fun q => (test q).trans (hw q).symm)
    rw [eq,← map_at iso.inverse ex]
    exact iso.unscale w mw
  intro z mz no
  have bad := mt (pass_iff lx bp.1 mz (Q := Q) hQ ho).mp no
  rw [((run _ mz).resolve_left (fun h => bad h.1)).2]
  exact (iso.middle ha).2.1

end
end IU11122
