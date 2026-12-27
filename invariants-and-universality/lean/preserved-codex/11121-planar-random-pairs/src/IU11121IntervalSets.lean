import IU11121RankStrict
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

def OpenUnit (V : ZFCModel.{0}) (o i : V.obj) :=
  ∀ t, V.mem t i ↔ Cut V.toSets t ∧ t ≠ V.empty ∧ LT V.toSets t o

theorem unit_interval (V : ZFCModel.{0}) (o : V.obj) : ∃ i, OpenUnit V o i := by
  obtain ⟨d,h⟩ := all_cuts V
  obtain ⟨i,hi⟩ := V.cut d (push V.empty (V.env o)) (fun s =>
    s 0 ≠ s 1 ∧ V.sub (s 0) (s 2) ∧ s 0 ≠ s 2) (by sets16410)
  exact ⟨i,fun t => (hi _).trans (and_congr (h t) Iff.rfl)⟩

def Rays (V : ZFCModel.{0}) (i a : V.obj) :=
  ∃ t, V.mem t i ∧ Ray V.toSets i t a

theorem dRays (V : ZFCModel.{0}) (i a : Nat) :
    V.D (fun z => Rays V (z i) (z a)) := by unfold Rays Ray LT; sets16410

theorem ray_algebra (V : ZFCModel.{0}) (i : V.obj) :
    ∃ b, Generated V.toSets i b (Rays V i) := by
  obtain ⟨b,h⟩ := V.cut (V.power i) (push i (V.env V.omega)) (fun z =>
    ∀ c, Closed V (z 1) (z 2) c → (∀ a, Rays V (z 1) a → V.mem a c) → V.mem (z 0) c) (by
      repeat first | apply dClosed | apply dRays | apply D.atom | apply D.imp | apply D.every)
  have read (a) : V.mem a b ↔ V.sub a i ∧ ∀ c, Sigma V.toSets i c →
      (∀ a, Rays V i a → V.mem a c) → V.mem a c :=
    (h a).trans (and_congr (V.laws.power_spec _ _) (forall_congr' fun _ =>
      imp_congr_left (closed_iff (V := V))))
  refine ⟨b,⟨fun _ m => (V.laws.power_spec _ _).mpr ((read _).mp m).1,
    (read _).mpr ⟨fun _ m => m,fun _ sig _ => sig.2.1⟩,?_,?_⟩,?_,
    fun c s rays a ha => ((read _).mp ha).2 c s rays⟩
  · intro a d t ha hd df
    obtain ⟨ai,w⟩ := (read _).mp ha
    exact (read _).mpr ⟨fun _ m => ai _ ((df _).mp m).1,fun c s rays =>
      s.2.2.1 _ _ _ (w c s rays) (((read _).mp hd).2 c s rays) df⟩
  · intro u a mu un
    refine (read _).mpr ⟨?_,fun c s rays => s.2.2.2 u a
      ⟨mu.1,fun i hi => ⟨((read _).mp (mu.2 _ hi).1).2 c s rays,(mu.2 _ hi).2⟩⟩ un⟩
    intro z hz
    obtain ⟨n,hn,m⟩ := (un _).mp hz
    exact ((read _).mp (mu.2 _ hn).1).1 _ m
  rintro a ⟨t,ht,ray⟩
  exact (read _).mpr ⟨fun _ m => ((ray _).mp m).1,fun _ _ r => r a ⟨t,ht,ray⟩⟩

variable (P : Data V V.omega x b c f g) (rank : Ranks V x b g l)
include P rank

theorem rank_zeroes :
    ∃ z, V.mem z b ∧ V.app g z = V.empty ∧
      ∀ r, V.mem r z ↔ V.mem r x ∧ V.app l r = V.empty := by
  obtain ⟨_,ml⟩ := rank.1
  obtain ⟨z,hz⟩ := V.cut x (push l (V.env V.empty))
    (fun t => V.atPair (t 1) (t 0) (t 2)) (by sets16410)
  have eq (r) : V.mem r z ↔ V.mem r x ∧ V.app l r = V.empty :=
    (hz _).trans (and_congr_right fun h => ⟨map_at ml,fun e => e ▸ (ml.2 _ h).2⟩)
  have zb : V.mem z b := by
    apply initial_event P.alg (fun _ h => ((eq _).mp h).1)
    intro r s hr hs lt
    obtain ⟨rx,e⟩ := (eq _).mp hr
    exact (eq _).mpr ⟨hs,empty_bound (V := V) (e ▸ rank_mono P rank hs rx lt)⟩
  exact ⟨z,zb,rank_atomless P rank (zero_cut V) (finite_zero V _).1 zb (fun _ h => ((eq _).mp h).2),eq⟩

theorem rank_truncated (ct : Cut V.toSets t) (tx : V.sub t (V.app g x)) :
    ∃ a, V.mem a b ∧ V.app g a = t ∧
      ∀ r, V.mem r a ↔ V.mem r x ∧ V.app l r ≠ V.empty ∧ LT V.toSets (V.app l r) t := by
  obtain ⟨d,hd,eq,rd⟩ := rank_uniform P rank ct tx
  obtain ⟨z,hz,ez,rz⟩ := rank_zeroes P rank
  obtain ⟨a,df⟩ := difference V.laws d z
  have ha := P.diff hd hz df
  obtain ⟨u,cap⟩ := intersection V.laws d z
  have hu := P.cap hd hz cap
  have zero := empty_bound (V := V) (ez ▸ P.mono hu hz (fun _ m => ((cap _).mp m).2))
  have add := P.additive hu ha (t := d) (fun _ m n => ((df _).mp n).2 ((cap _).mp m).2)
    (fun w => by rw [cap,df]; tauto)
  refine ⟨a,ha,?_,fun r => by rw [df,rd,rz]; tauto⟩
  rcases add with e|e|e
  · exact e.2.trans eq
  · exact e.1.trans (zero.symm.trans (e.2.trans eq))
  exact (e.1 zero).elim

end
end IU11121.ProductSpace
