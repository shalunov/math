import IU11122SimpleTables
import IU11122OldArithmetic
set_option maxHeartbeats 8500000
set_option maxRecDepth 3400
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

theorem generic_point (pr : Probability V.toSets x b μ)
    {G : Set V.obj} (gen : Generic (randomOrder V.laws pr) G) (hl : l ∈ G) :
    ∃ z, V.mem z l ∧ V.mem z x := by
  have pl : Positive V.toSets b μ l := gen.valid _ hl
  have sub := (V.laws.power_spec _ _).mp (pr.1.1 _ pl.1)
  by_contra no
  have eq : l = V.empty := empty_bound (V := V)
    (fun z m => (no ⟨z,m,sub z m⟩).elim)
  exact pl.2 (by rw [eq]; exact pr.2.2.2.1)

/-- The actual filter meets the ground partition for every internally
finite support, even when its size is externally nonstandard. -/
theorem generic_cylinder (alg : Algebra V j x b) (pr : Probability V.toSets x b μ)
    {G : Set V.obj} (gen : Generic (randomOrder V.laws pr) G)
    (fin : FiniteSubset V.toSets u j) :
    ∃ a e, V.Map a u V.two ∧ V.mem e b ∧ Cylinder V.toSets x u a e ∧ e ∈ G := by
  obtain ⟨t,ht⟩ := V.map_space u V.two
  obtain ⟨w,wn,f,mf,inj,_⟩ := finite_space fin.2 ht
  have sm : V.AtMost t V.omega := ZFCModel.trans (show V.AtMost t w from ⟨f,mf,inj⟩)
    (sub_bound (V.omega_ord.1 _ wn))
  obtain ⟨p,hp⟩ := gen.nonempty
  obtain ⟨z,_,hz⟩ := generic_point pr gen hp
  obtain ⟨v,mv,_⟩ := restrict_map (V := V) ((alg.1 z).mp hz) fin.1
  obtain ⟨q,mq,on⟩ := onto_of_small sm ⟨v,(ht _).mpr mv⟩
  have m (n) (hn : V.mem n V.omega) := (ht _).mp (mq.2 n hn).1
  obtain ⟨R,hR⟩ := V.relate V.omega b (push q (V.env x))
    (fun s => ∃ a, V.atPair (s 2) (s 0) a ∧
      ∀ r, V.mem r (s 1) ↔ V.mem r (s 3) ∧ V.sub a r) (by int16410)
  obtain ⟨g,mg,sel⟩ := select hR (by
    intro n hn
    obtain ⟨e,me,cy,_⟩ := cylinder alg fin (m n hn)
    exact ⟨e,me,_,(mq.2 n hn).2,fun r => (cy r).trans
      (and_congr_right fun hr => (graph_sub (V := V) (m n hn) ((alg.1 r).mp hr) fin.1).symm)⟩)
  have cy (n) (hn : V.mem n V.omega) :
      Cylinder V.toSets x u (V.app q n) (V.app g n) := by
    obtain ⟨a,qa,h⟩ := sel n hn
    have eq : V.app q n = a := map_at mq qa
    subst a
    exact fun r => (h r).trans (and_congr_right fun hr =>
      graph_sub (V := V) (m n hn) ((alg.1 r).mp hr) fin.1)
  have un : UnionSeq V.toSets g x := by
    intro r
    constructor
    · intro rx
      obtain ⟨a,ma,read⟩ := restrict_map (V := V) ((alg.1 r).mp rx) fin.1
      obtain ⟨n,hn,rfl⟩ := on a ((ht a).mpr ma)
      exact ⟨n,hn,(cy n hn r).mpr ⟨rx,fun i hi => (read _ hi).symm⟩⟩
    · rintro ⟨n,hn,h⟩
      exact ((cy n hn r).mp h).1
  have px := (V.laws.power_spec _ _).mp (pr.1.1 _ (show Positive V.toSets b μ p from
    gen.valid p hp).1)
  have gx := lift_event V.laws pr gen hp pr.1.2.1 (agrees_sub V.laws pr px)
  obtain ⟨n,hn,h⟩ := (union_truth alg pr mg un gen).mp gx
  exact ⟨_,_,m n hn,(mg.2 n hn).1,cy n hn,h⟩

variable {T H U τ : V.obj}
def Hit (V : ZFCModel.{0}) (F u T i : V.obj) :=
  ∃ e z, V.atPair T i e ∧ V.mem z e ∧
    ∀ k, V.mem k u → ∃ v, V.atPair F k v ∧ V.atPair z k v

theorem dHit (V : ZFCModel.{0}) (F u T i : Nat) :
    V.D (fun s => Hit V (s F) (s u) (s T) (s i)) := by
  unfold Hit
  int16410

variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

def ArrayRead (F : (𝓔).obj) :=
  (𝓔).Map F (ι j) (𝓔).two ∧
    ∀ u a e, FiniteSubset V.toSets u j → V.Map a u V.two →
      Cylinder V.toSets x u a e → e ∈ G →
      ∀ i, V.mem i u → (𝓔).app F (ι i) = ι (V.app a i)

theorem sample (F : (𝓔).obj) (bits : ArrayRead fair P gen F)
    (fin : FiniteSubset V.toSets u j) (hl : l ∈ G) :
    ∃ z, V.mem z l ∧ V.mem z x ∧ ∀ i, V.mem i u → (𝓔).app F (ι i) = ι (V.app z i) := by
  have pr := fair.2.2.2.1
  have alg : Algebra V j x b := ⟨fair.2.1,fair.2.2.1⟩
  obtain ⟨a,e,ma,me,cy,ge⟩ := generic_cylinder alg pr gen fin
  obtain ⟨w,iw⟩ := intersection V.laws l e
  have ml : V.mem l b := (show Positive V.toSets b μ l from gen.valid _ hl).1
  obtain ⟨z,mz,hx⟩ := generic_point pr gen ((filter_cap V.laws pr gen ml me iw).mpr ⟨hl,ge⟩)
  obtain ⟨zl,ze⟩ := (iw z).mp mz
  exact ⟨z,zl,hx,fun i hi => (bits.2 u a e fin ma cy ge i hi).trans
    (congrArg ι (((cy z).mp ze).2 i hi).symm)⟩

theorem hit_sample (F : (𝓔).obj) (bits : ArrayRead fair P gen F)
    (ay : Algebra V s y c) (sj : V.sub s j) (us : V.sub u s)
    (mt : V.Map T n c) (ie : V.atPair T i e) (co : Controls V y e u)
    (zy : V.mem z y) (agree : ∀ i, V.mem i u → (𝓔).app F (ι i) = ι (V.app z i)) :
    Hit 𝓔 F (ι u) (ι T) (ι i) ↔ V.mem z e := by
  have mz := (ay.1 z).mp zy
  constructor
  · rintro ⟨a,w,ta,wa,ok⟩
    have me := check_map P gen mt
    have eq := (map_at me ta).symm.trans (map_at me ((old_edge P gen T i e).mpr ie))
    subst a
    obtain ⟨v,ve,rfl⟩ := (old_members P gen e _).mp wa
    have ec := (pair_domain mt ie).2
    have vy := (V.laws.power_spec _ _).mp (ay.2.1.1 _ ec) _ ve
    have mv := (ay.1 v).mp vy
    refine (co v z vy zy ?_).mp ve
    intro k a hk
    obtain ⟨w,fw,vw⟩ := ok (ι k) ((old_iff P gen _ _).mpr hk)
    have vw' := map_at (check_map P gen mv) vw
    rw [check_app P gen mv (us _ hk)] at vw'
    have kv := check_injective P gen (vw'.trans ((map_at bits.1 fw).symm.trans (agree k hk)))
    exact ⟨fun m => (kv.symm.trans (map_at mv m)) ▸ (mz.2 _ (us _ hk)).2,
      fun m => (kv.trans (map_at mz m)) ▸ (mv.2 _ (us _ hk)).2⟩
  · intro ze
    refine ⟨ι e,ι z,(old_edge P gen T i e).mpr ie,(old_iff P gen _ _).mpr ze,?_⟩
    intro v hv
    obtain ⟨k,hk,rfl⟩ := (old_members P gen u _).mp hv
    have h := (bits.1.2 (ι k) ((old_iff P gen _ _).mpr (sj _ (us _ hk)))).2
    rw [agree k hk] at h
    exact ⟨_,h,(old_edge P gen z _ _).mpr (mz.2 _ (us _ hk)).2⟩

end
end IU11122
