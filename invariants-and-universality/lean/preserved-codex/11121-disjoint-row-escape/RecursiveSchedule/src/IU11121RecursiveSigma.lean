import IU11121RecursiveDomain
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

theorem add_small (sm : V.AtMost s V.omega) (a : V.obj) :
    V.AtMost (V.adjoin s a) V.omega := by
  obtain ⟨_,_,tm,st,at'⟩ := enlarge (V := V) (s := s) (L := V.adjoin s a)
    (fun _ h => (V.adjoin_iff _ _ _).mpr (.inl h)) sm ((V.adjoin_iff _ _ _).mpr (.inr rfl))
  exact ZFCModel.trans (sub_bound (fun z m =>
    ((V.adjoin_iff _ _ _).mp m).elim (st z) (fun e => e.symm ▸ at'))) tm

theorem range_small (mf : V.Map f V.omega b) :
    ∃ k, V.sub k b ∧ V.AtMost k V.omega ∧ ∀ e, V.mem e k ↔ ∃ n, V.mem n V.omega ∧ V.app f n = e := by
  obtain ⟨k,hk⟩ := V.cut b (V.env f) (fun z => ∃ n, V.atPair (z 1) n (z 0)) (by sets16410)
  obtain ⟨r,hr⟩ := V.relate k V.omega (V.env f)
    (fun z => V.atPair (z 2) (z 1) (z 0)) (by sets16410)
  obtain ⟨g,mg,ev⟩ := select hr (by
    intro e he
    obtain ⟨_,n,en⟩ := (hk _).mp he
    exact ⟨n,(pair_domain mf en).1,en⟩)
  refine ⟨k,fun _ h => ((hk _).mp h).1,⟨g,mg,?_⟩,?_⟩
  · intro x y hx hy eq
    exact (map_at mf (ev _ hx)).symm.trans ((congrArg (V.app f) eq).trans (map_at mf (ev _ hy)))
  intro e
  constructor
  · intro he
    exact ⟨_,(mg.2 _ he).1,map_at mf (ev _ he)⟩
  rintro ⟨n,hn,rfl⟩
  exact (hk _).mpr ⟨(mf.2 _ hn).1,n,(mf.2 _ hn).2⟩

theorem Plans.sub (pl : Plans V i p D r) (ma : V.mem a D) : V.sub a p :=
  (V.laws.power_spec _ _).mp (((pl.1 _).mp ma).1)

theorem Plans.neg (pl : Plans V i p D r) (ma : V.mem a D)
    (di : Diff V.toSets p a d) : V.mem d D := by
  refine pl.2.2.2.1 d _ (fun _ m => ((di _).mp m).1) (countable_one V a)
    (fun _ h => ((Forcing.singleton_iff V.laws _ _).mp h).symm ▸ ma) (.inl ?_)
  intro z
  rw [di]
  simp only [Forcing.singleton_iff V.laws, exists_eq_left]

theorem Plans.sigma (pl : Plans V i p D r) : Sigma V.toSets p D := by
  have nil : V.AtMost V.empty V.omega := sub_bound (fun _ h => (V.laws.empty_spec _ h).elim)
  have full := pl.2.2.2.1 p _ (fun _ h => h) nil (fun _ h => (V.laws.empty_spec _ h).elim)
    (.inl (fun _ => ⟨fun m => ⟨m,fun ⟨_,h,_⟩ => V.laws.empty_spec _ h⟩,And.left⟩))
  refine ⟨fun _ h => ((pl.1 _).mp h).1,full,?_,?_⟩
  · intro a b d ha hb di
    obtain ⟨e,de⟩ := difference V.laws p a
    have he := pl.neg ha de
    have jk : V.sub (V.adjoin (V.singleton e) b) D := by
      intro z hz
      rcases (V.adjoin_iff _ _ _).mp hz with l|rfl
      · exact ((Forcing.singleton_iff V.laws _ _).mp l).symm ▸ he
      exact hb
    refine pl.2.2.2.1 d _ (fun _ m => pl.sub ha _ ((di _).mp m).1)
      (add_small (countable_one V e) b) jk (.inl ?_)
    intro z
    have pick : (∃ u, V.mem u (V.adjoin (V.singleton e) b) ∧ V.mem z u) ↔
        V.mem z e ∨ V.mem z b := by
      simp only [V.adjoin_iff,Forcing.singleton_iff V.laws,or_and_right,exists_or,exists_eq_left]
    rw [di,pick,de]
    have := pl.sub ha z
    tauto
  intro f a mf un
  obtain ⟨k,sub,sm,hk⟩ := range_small mf
  have ap : V.sub a p := by
    intro z m
    obtain ⟨n,hn,mn⟩ := (un _).mp m
    exact pl.sub (mf.2 _ hn).1 _ mn
  obtain ⟨t,dt⟩ := difference V.laws p a
  have mt : V.mem t D := by
    refine pl.2.2.2.1 t k (fun _ m => ((dt _).mp m).1) sm sub (.inl ?_)
    intro z
    rw [dt,un]
    refine and_congr_right fun _ => not_congr ⟨fun ⟨n,hn,m⟩ =>
      ⟨_,(hk _).mpr ⟨n,hn,rfl⟩,m⟩,?_⟩
    rintro ⟨e,he,m⟩
    obtain ⟨n,hn,rfl⟩ := (hk _).mp he
    exact ⟨n,hn,m⟩
  refine pl.neg mt (fun z => ?_)
  rw [dt]
  have := ap z
  tauto

end
end IU11121.Spectra.Recursive
