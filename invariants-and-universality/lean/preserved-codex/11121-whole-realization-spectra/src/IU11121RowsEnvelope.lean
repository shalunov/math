import IU11121RowsDecoder
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def OuterSequence (V : ZFCModel.{0}) (b g a w : V.obj) :=
  V.Map w V.omega b ∧ (∀ n, V.mem n V.omega → V.sub a (V.app w n)) ∧
    ∀ t, V.mem t b → (∀ n, V.mem n V.omega → V.sub t (V.app w n)) → V.sub (V.app g t) (V.app g a)

theorem outer_sequence (P : Data V j x b c f g) (ma : V.mem a b) :
    ∃ w, OuterSequence V b g a w ∧ ∀ n, V.mem n V.omega → Opens V c (V.app w n) := by
  obtain ⟨Q,h,rq,mh,oh⟩ := IU11122.ratio_codes V
  obtain ⟨u,ub,op⟩ := family_opens P.alg P.led.1
  obtain ⟨_,mg⟩ := P.ext.1
  obtain ⟨r,hr⟩ := V.relate V.omega u (push h (push a (push g (V.env (V.app g a)))))
    (fun s => ∃ q y, V.atPair (s 2) (s 0) q ∧ V.atPair (s 4) (s 1) y ∧ V.sub (s 3) (s 1) ∧
      ((∃ t, PosRat V.toSets t ∧ RatLT V.toSets t q ∧ ¬ V.mem t (s 5)) → ¬ V.mem q y)) (by
        apply D.some
        apply D.some
        apply D.both (D.atPair V _ _ _)
        apply D.both (D.atPair V _ _ _)
        apply D.both (by sets16410)
        apply D.imp _ (by sets16410)
        apply D.some
        exact (dRat V _).both ((dLt V _ _).both (D.neg (D.atom V _ _))))
  obtain ⟨w,mw,ev⟩ := select hr (by
    intro n mn
    by_cases wait : ∃ t, PosRat V.toSets t ∧ RatLT V.toSets t (V.app h n) ∧ ¬ V.mem t (V.app g a)
    · obtain ⟨t,pt,lt,no⟩ := wait
      obtain ⟨d,md,od,ad,bd⟩ := upper_approx P.alg P.led P.ext ma pt
        ((rq _).mp (mh.2 _ mn).1) lt no
      exact ⟨d,(op _).mpr od,_,_,(mh.2 _ mn).2,(mg.2 _ md).2,ad,fun _ => bd⟩
    exact ⟨x,(op _).mpr (opens_basic ((P.led.1 _).mpr (local_full V j x))),
      _,_,(mh.2 _ mn).2,(mg.2 _ P.alg.2.1.2.1).2,P.sub ma,fun h => (wait h).elim⟩)
  have mw' : V.Map w V.omega b := ⟨mw.1,fun _ mn => ⟨ub _ (mw.2 _ mn).1,(mw.2 _ mn).2⟩⟩
  refine ⟨w,⟨mw',?_,?_⟩,fun _ mn => (op _).mp (mw.2 _ mn).1⟩
  · intro n mn
    obtain ⟨_,_,_,_,m,_⟩ := ev n mn
    exact m
  intro t mt sub z mz
  by_contra no
  obtain ⟨pz,q,mq,lt⟩ := (P.cut mt).2.1 _ mz
  obtain ⟨n,mn,eq⟩ := oh _ ((rq _).mpr (((P.cut mt).2.1 _ mq).1))
  obtain ⟨s,y,hs,hy,_,lim⟩ := ev n mn
  change V.atPair h n s at hs
  change V.atPair g (V.app w n) y at hy
  have eq' : q = s := eq.symm.trans (map_at mh hs)
  apply lim ⟨z,pz,eq' ▸ lt,no⟩
  rw [← map_at mg hy,← eq']
  exact P.mono mt (mw'.2 _ mn).1 (sub _ mn) _ mq

variable (R : RandomOver V W k) (P : Data V R.bits R.space R.events c f R.ν)
include P

theorem outer_sequence_truth (ma : V.mem a R.events) (seq : OuterSequence V R.events R.ν a w) :
    W.mem (R.old a) R.G ↔ ∀ n, V.mem n V.omega → W.mem (R.old (V.app w n)) R.G := by
  refine ⟨fun ha _ mn => above_set R P ha (seq.1.2 _ mn).1 (seq.2.1 _ mn),?_⟩
  intro all
  obtain ⟨r,hr⟩ := V.relate V.omega R.events (push w (V.env R.space))
    (fun s => ∃ u, V.atPair (s 2) (s 0) u ∧ Diff V.toSets (s 3) u (s 1)) (by
      unfold Diff
      sets16410)
  obtain ⟨v,mv,ev⟩ := select hr (by
    intro n mn
    obtain ⟨d,dd⟩ := difference V.laws R.space (V.app w n)
    exact ⟨d,P.diff P.alg.2.1.2.1 (seq.1.2 _ mn).1 dd,_,(seq.1.2 _ mn).2,dd⟩)
  have df (n) (mn : V.mem n V.omega) : Diff V.toSets R.space (V.app w n) (V.app v n) := by
    obtain ⟨u,h,du⟩ := ev _ mn
    change V.atPair w n u at h
    rw [map_at seq.1 h]
    exact du
  obtain ⟨s,ms,un⟩ := union_event (V := V) P.alg.2.1 mv
  obtain ⟨d,ds⟩ := difference V.laws R.space s
  have md := P.diff P.alg.2.1.2.1 ms ds
  have hit : W.mem (R.old d) R.G := by
    rw [test_compl R P ms ds,test_union R P mv un]
    exact fun ⟨n,mn,h⟩ => (test_compl R P (seq.1.2 _ mn).1 (df n mn)).mp h (all _ mn)
  have sub : V.sub a d := by
    intro z mz
    refine (ds _).mpr ⟨P.sub ma _ mz,?_⟩
    intro m
    obtain ⟨n,mn,vz⟩ := (un _).mp m
    exact ((df _ mn z).mp vz).2 (seq.2.1 _ mn _ mz)
  have eq := sub_eq (V := V) (P.mono ma md sub) (seq.2.2 _ md (by
    intro n mn z mz
    obtain ⟨m1,m2⟩ := (ds _).mp mz
    exact by_contra fun no => m2 ((un _).mpr ⟨n,mn,(df _ mn _).mpr ⟨m1,no⟩⟩)))
  obtain ⟨t,dt⟩ := difference V.laws d a
  have emp := P.cut (event_empty P.alg)
  rw [P.empty] at emp
  have nil : V.app R.ν t = V.empty := by
    apply empty_bound (V := V)
    apply reflect_sub (P.cut (P.diff md ma dt)) emp 1
    intro m hm
    have h' := (P.partition_cost md ma sub dt hm).1
    unfold cost at h'
    rw [eq] at h'
    rw [idx_zero V hm emp,zero_add]
    grind only
  exact R.weaker d a hit ⟨ma,fun h => (in_ground R hit).2 (eq.symm.trans h)⟩ ⟨t,dt,nil⟩

end
end IU11121.Spectra.FreshRows
