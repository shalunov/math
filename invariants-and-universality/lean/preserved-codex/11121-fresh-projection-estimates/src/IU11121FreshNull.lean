import IU11121FreshBlock
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive.Fresh

noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

theorem finite_zero (pr : Probability V.toSets x b μ) (mono : Mono V b μ)
    (mp : V.Map p V.omega b) (nil : ∀ i, V.mem i V.omega → V.app μ (V.app p i) = V.empty)
    {n : V.obj} (hn : V.mem n V.omega) (he : V.mem e b) (cu : Cup V n p e) :
    V.app μ e = V.empty := by
  let P (z : Nat → V.obj) := ∀ d, V.mem d (z 1) → Cup V (z 0) (z 2) d →
    V.atPair (z 3) d (z 4)
  let s := push b (push p (push μ (V.env V.empty)))
  have defn : V.D P := by unfold P Cup; sets16410
  obtain ⟨_,mg⟩ := pr.2.1
  have base : P (push V.empty s) := by
    change ∀ d, V.mem d b → Cup V V.empty p d → V.atPair μ d V.empty
    intro d hd cd
    have eq := V.laws.ext d V.empty fun z =>
      ⟨fun h => (let ⟨i,_,m,_⟩ := (cd z).mp h; (V.laws.empty_spec _ m).elim),
        fun m => (V.laws.empty_spec _ m).elim⟩
    subst d
    have h := (mg.2 _ hd).2
    rw [pr.2.2.2.1] at h
    exact h
  have step (k) (hk : V.mem k V.omega) (ih : P (push k s)) : P (push (V.succ k) s) := by
    change ∀ d, V.mem d b → Cup V k p d → V.atPair μ d V.empty at ih
    change ∀ d, V.mem d b → Cup V (V.succ k) p d → V.atPair μ d V.empty
    intro d hd cd
    have sub := V.omega_ord.1 k hk
    obtain ⟨a,ha,ca⟩ := slice_cup pr.1 (sub_bound sub) mp sub
    have zero : V.app μ d = V.empty := by
      apply split_null V.laws pr hd ha (map_at mg (ih _ ha ca))
      intro t ht dt
      have st : V.sub t (V.app p k) := by
        intro z hz
        obtain ⟨zd,za⟩ := (dt z).mp hz
        obtain ⟨i,hi,hi'⟩ := ((cup_iff mp (V.omega_ord.1 _ (V.laws.infinity.1.2 _ hk))).mp cd z).mp zd
        rcases (V.mem_succ k i).mp hi with l|rfl
        · exact (za (((cup_iff mp sub).mp ca z).mpr ⟨i,l,hi'⟩)).elim
        exact hi'
      exact V.laws.ext _ _ fun z =>
        ⟨fun h => nil k hk ▸ mono _ _ ht (mp.2 _ hk).1 st z h,fun m => (V.laws.empty_spec _ m).elim⟩
    exact zero ▸ (mg.2 _ hd).2
  exact map_at mg (V.induct s P defn base step n hn e he cu)

theorem countable_zero (pr : Probability V.toSets x b μ) (mono : Mono V b μ)
    (mp : V.Map p V.omega b) (nil : ∀ i, V.mem i V.omega → V.app μ (V.app p i) = V.empty)
    (cu : UnionSeq V.toSets p e) : V.app μ e = V.empty := by
  obtain ⟨t,ht⟩ := V.relate V.omega b (V.env p)
    (fun z => Cup V (z 0) (z 2) (z 1)) (by unfold Cup; sets16410)
  change V.Rel V.omega b t (fun n a => Cup V n p a) at ht
  obtain ⟨q,mq,cq⟩ := select ht (fun n hn =>
    slice_cup pr.1 (sub_bound (V.omega_ord.1 n hn)) mp (V.omega_ord.1 n hn))
  have eq (n) (hn : V.mem n V.omega) := (cup_iff mp (V.omega_ord.1 n hn)).mp (cq n hn)
  have inc : Inc V.toSets q := by
    intro n hn z hz
    obtain ⟨i,hi,h⟩ := (eq n hn z).mp hz
    exact (eq _ (V.laws.infinity.1.2 _ hn) z).mpr ⟨i,(V.mem_succ n i).mpr (.inl hi),h⟩
  have un : UnionSeq V.toSets q e := by
    intro z
    rw [cu]
    constructor
    · rintro ⟨i,hi,h⟩
      have hs := V.laws.infinity.1.2 i hi
      exact ⟨_,hs,(eq _ hs z).mpr ⟨i,(V.mem_succ i i).mpr (.inr rfl),h⟩⟩
    rintro ⟨n,hn,hz⟩
    obtain ⟨i,hi,h⟩ := (eq n hn z).mp hz
    exact ⟨i,V.omega_ord.1 _ hn _ hi,h⟩
  apply V.laws.ext
  intro z
  refine ⟨fun h => ?_,fun h => (V.laws.empty_spec _ h).elim⟩
  obtain ⟨n,hn,m⟩ := (pr.2.2.2.2.2.2 q e mq inc un z).mp h
  exact finite_zero pr mono mp nil hn (mq.2 _ hn).1 (cq n hn) ▸ m

end
end IU11121.Spectra.Recursive.Fresh
