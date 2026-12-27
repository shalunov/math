import IU11121FreshBase
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive.Fresh

noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

structure Reader (V : ZFCModel.{0}) (x b : V.obj) (H : V.obj → Prop) : Prop where
  space : H x
  empty : ¬ H V.empty
  up : ∀ {a d}, H a → V.mem d b → V.sub a d → H d
  diff : ∀ {a d}, V.mem a b → Diff V.toSets x a d → (H d ↔ ¬ H a)
  union : ∀ {p e}, V.Map p V.omega b → UnionSeq V.toSets p e →
    (H e ↔ ∃ n, V.mem n V.omega ∧ H (V.app p n))
  both : ∀ {a d e}, H a → H d → (∀ z, V.mem z e ↔ V.mem z a ∧ V.mem z d) → H e

variable {H : V.obj → Prop}

theorem Reader.cup (rd : Reader V x b H) (sig : Sigma V.toSets x b) (sm : V.AtMost I V.omega)
    (mA : V.Map A I b) (he : V.mem e b) (cu : Cup V I A e) :
    H e ↔ ∃ i, V.mem i I ∧ H (V.app A i) := by
  have u := (cup_iff mA (fun _ h => h)).mp cu
  refine ⟨?_,fun ⟨i,hi,h⟩ => rd.up h he (fun _ hz => (u _).mpr ⟨i,hi,hz⟩)⟩
  intro h
  by_cases ne : ∃ i, V.mem i I
  · obtain ⟨a,p,_,ca,mp,un,ev⟩ := countable sig sm ne mA
    have eq := V.laws.ext e a fun z => (cu z).trans (ca z).symm
    obtain ⟨n,hn,r⟩ := (rd.union mp un).mp (eq ▸ h)
    obtain ⟨i,hi,ei⟩ := ev n hn
    exact ⟨i,hi,ei ▸ r⟩
  have eq : e = V.empty := V.laws.ext _ _ fun z =>
    ⟨fun t => (ne (let ⟨i,hi,_⟩ := (u z).mp t; ⟨i,hi⟩)).elim,
      fun t => (V.laws.empty_spec _ t).elim⟩
  exact (rd.empty (eq ▸ h)).elim

theorem Reader.shrink (rd : Reader V x b H) (pr : Probability V.toSets x b μ)
    (mono : ∀ a d, V.mem a b → V.mem d b → V.sub a d → V.sub (V.app μ a) (V.app μ d))
    (pos : ∀ a, H a → V.app μ a ≠ V.empty) (mA : V.Map A V.omega b)
    (small : ∀ q, ∃ n, V.mem n V.omega ∧ ¬ V.mem q (V.app μ (V.app A n))) :
    ∃ n, V.mem n V.omega ∧ ¬ H (V.app A n) := by
  obtain ⟨e,he,m⟩ := slice_meet pr.1 (V.refl_bound _) mA (fun _ h => h)
  have meet := (meet_iff mA (fun _ h => h)).mp m
  obtain ⟨t,ht⟩ := V.relate V.omega b (push A (V.env x))
    (fun z => ∃ a, V.atPair (z 2) (z 0) a ∧ ∀ y, V.mem y (z 1) ↔ V.mem y (z 3) ∧ ¬V.mem y a)
    (by sets16410)
  obtain ⟨p,mp,hp⟩ := select ht (by
    intro i hi
    obtain ⟨d,df⟩ := difference V.laws x (V.app A i)
    exact ⟨d,pr.1.2.2.1 _ _ _ pr.1.2.1 (mA.2 _ hi).1 df,_,(mA.2 _ hi).2,df⟩)
  have df (n) (hn : V.mem n V.omega) : Diff V.toSets x (V.app A n) (V.app p n) := by
    obtain ⟨a,pa,da⟩ := hp n hn
    rw [show V.app A n = a from map_at mA pa]
    exact da
  obtain ⟨d,dd⟩ := difference V.laws x e
  have ud : UnionSeq V.toSets p d := by
    intro z
    rw [dd,meet]
    constructor
    · rintro ⟨hz,h⟩
      apply Classical.byContradiction
      exact fun no => h ⟨hz,fun n hn => Classical.byContradiction fun bad =>
        no ⟨n,hn,(df n hn z).mpr ⟨hz,bad⟩⟩⟩
    rintro ⟨n,hn,r⟩
    obtain ⟨hz,off⟩ := (df n hn z).mp r
    exact ⟨hz,fun v => off (v.2 n hn)⟩
  suffices ne : ¬ H e by
    obtain ⟨n,hn,h⟩ := (rd.union mp ud).mp ((rd.diff he dd).mpr ne)
    exact ⟨n,hn,(rd.diff (mA.2 _ hn).1 (df n hn)).mp h⟩
  intro h
  apply pos e h
  apply V.laws.ext
  intro q
  obtain ⟨n,hn,nq⟩ := small q
  have sub : V.sub e (V.app A n) := fun z hz => ((meet z).mp hz).2 n hn
  exact ⟨fun m => (nq (mono _ _ he (mA.2 _ hn).1 sub _ m)).elim,
    fun t => (V.laws.empty_spec _ t).elim⟩

end
end IU11121.Spectra.Recursive.Fresh
