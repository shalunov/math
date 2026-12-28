import IU13BNativeNORInclusion

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

namespace IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Wadge

variable {M : ZFCModel.{0}}

def PrefixClear (M : ZFCModel.{0}) (A L K I z u s x : M.obj) :=
  (¬∃ n, M.mem n u ∧ M.atPair K x n) ∧
    ¬∃ y, M.mem y A ∧ M.atPair L x y ∧ Read M I s y z

def PrefixRejects (M : ZFCModel.{0}) (N A L K I z B D k u s x v : M.obj) :=
  (∃ n, M.mem n N ∧ M.atPair K x n ∧ M.atPair B n v ∧
    (M.mem n k → M.mem n u)) ∨
  ∃ y j, M.mem y A ∧ M.atPair L x y ∧ M.atPair I y j ∧ M.atPair D j v ∧
    ∀ a, Read M I s y a → a = z

/-- Mere local consistency, not existential extendibility. An unseen
coordinate is allowed, but every observed obligation has the exact
original truth value, and a malformed code is rejected immediately. -/
def NORPrefix (M : ZFCModel.{0}) (N A L K I z B D k u s : M.obj) :=
  ∀ x, M.mem x A → ∀ v, Read M I s x v →
    (v = z → PrefixClear M A L K I z u s x) ∧
    (v ≠ z → PrefixRejects M N A L K I z B D k u s x v)

def SignedPrefix (M : ZFCModel.{0}) (I z x s : M.obj) (sign : Bool) :=
  ∀ v, Read M I s x v → if sign then v = z else v ≠ z

variable {A I z B D L K t b x k u s : M.obj}

theorem prefixRead_mono (sub : M.sub s b) {x v : M.obj} :
    Read M I s x v → Read M I b x v :=
  fun ⟨j,i,p⟩ => ⟨j,i,sub _ p⟩

theorem prefixRead_at (c : Codebook M A I z B D) (sm : M.Map s k M.omega)
    (sub : M.sub s b) (bm : M.Map b M.omega M.omega)
    {y v : M.obj} (ya : M.mem y A) (yk : M.mem (M.app I y) k) :
    Read M I s y v ↔ Read M I b y v := by
  refine ⟨prefixRead_mono sub,?_⟩
  intro h
  exact ⟨_,(c.idx.2 _ ya).2,
    ((map_at bm (sub _ (sm.2 _ yk).2)).symm.trans ((read_at c bm ya).mp h)) ▸
      (sm.2 _ yk).2⟩

/-- Every actual valid completion passes every literal restricted
finite certificate test. -/
theorem valid_prefix (c : Codebook M A I z B D) (bm : M.Map b M.omega M.omega)
    (tr : real M t) (us : M.sub u k) (tv : same M k t u) (ss : M.sub s b)
    (h : Valid M A L K I z B D t b) : NORPrefix M M.omega A L K I z B D k u s := by
  intro y ya v read
  have rules := h _ ya _ (prefixRead_mono ss read)
  constructor
  · intro e
    obtain ⟨lb,lc⟩ := rules.1 e
    exact ⟨fun ⟨n,nu,yN⟩ => lb ⟨n,(tv _ (us _ nu)).mpr nu,yN⟩,
      fun ⟨j,jA,yj,jr⟩ => lc ⟨j,jA,yj,prefixRead_mono ss jr⟩⟩
  · intro no
    rcases rules.2 no with ⟨j,jt,yj,code⟩|⟨j,o,jA,yj,ij,code,hit⟩
    · exact .inl ⟨j,(M.laws.power_spec _ _).mp tr _ jt,yj,code,fun jk => (tv _ jk).mp jt⟩
    · exact .inr ⟨j,o,jA,yj,ij,code,fun w wr =>
        ((read_at c bm jA).mp (prefixRead_mono ss wr)).symm.trans ((read_at c bm jA).mp hit)⟩

theorem original_prefix_exists (bm : M.Map b M.omega M.omega)
    (kn : M.mem k M.omega) :
    ∃ u s, M.sub u k ∧ same M k t u ∧ M.Map s k M.omega ∧ M.sub s b := by
  obtain ⟨u,uu⟩ := M.cut k (M.env t) (fun v => M.mem (v 0) (v 1)) (by int16410)
  change ∀ j, M.mem j u ↔ M.mem j k ∧ M.mem j t at uu
  obtain ⟨s,sm,ss⟩ := restrict_map bm (M.omega_ord.1 _ kn)
  exact ⟨u,s,fun _ ju => ((uu _).mp ju).1,fun j jk => ((uu _).trans (and_iff_right jk)).symm,sm,ss⟩

/-- Conversely, actual prefix checks characterize validity of a full
interpreted tape, through one or two precisely identified addresses.
No use is made of the existence of a satisfactory extension of a prefix. -/
theorem valid_of_all_prefixes
    (c : Codebook M A I z B D) (bm : M.Map b M.omega M.omega) (tr : real M t)
    (pass : ∀ k, M.mem k M.omega → ∀ u s, M.sub u k → same M k t u →
      M.Map s k M.omega → M.sub s b → NORPrefix M M.omega A L K I z B D k u s) :
    Valid M A L K I z B D t b := by
  intro x xa v read
  let j := M.app I x
  have jw := (c.idx.2 _ xa).1
  have jS : M.mem j (M.succ j) := (M.mem_succ _ _).mpr (.inr rfl)
  have jSw := M.laws.infinity.1.2 _ jw
  constructor
  · intro hz
    constructor
    · rintro ⟨i,it,ki⟩
      have iw := (M.laws.power_spec _ _).mp tr _ it
      obtain ⟨n,nw,s₀,s₁⟩ := two_lengths jSw (M.laws.infinity.1.2 _ iw)
      obtain ⟨u,s,us,tu,sm,ss⟩ := original_prefix_exists (t := t) bm nw
      have rd := (prefixRead_at c sm ss bm xa (s₀ _ jS)).mpr read
      exact ((pass _ nw _ _ us tu sm ss _ xa _ rd).1 hz).1
        ⟨i,(tu _ (s₁ _ ((M.mem_succ _ _).mpr (.inr rfl)))).mp it,ki⟩
    · rintro ⟨y,ya,xy,yr⟩
      have yw := (c.idx.2 _ ya).1
      obtain ⟨n,nw,s₀,s₁⟩ := two_lengths jSw (M.laws.infinity.1.2 _ yw)
      obtain ⟨u,s,us,tu,sm,ss⟩ := original_prefix_exists (t := t) bm nw
      have rd := (prefixRead_at c sm ss bm xa (s₀ _ jS)).mpr read
      have yd := (prefixRead_at c sm ss bm ya (s₁ _ ((M.mem_succ _ _).mpr (.inr rfl)))).mpr yr
      exact ((pass _ nw _ _ us tu sm ss _ xa _ rd).1 hz).2 ⟨y,ya,xy,yd⟩
  · intro hz
    obtain ⟨u,s,us,tu,sm,ss⟩ := original_prefix_exists (t := t) bm jSw
    have rd := (prefixRead_at c sm ss bm xa jS).mpr read
    rcases (pass _ jSw _ _ us tu sm ss _ xa _ rd).2 hz with
      ⟨i,iw,ki,code,_⟩|⟨y,a,ya,xy,iy,code,_⟩
    · obtain ⟨n,nw,s₀,s₁⟩ := two_lengths jSw (M.laws.infinity.1.2 _ iw)
      obtain ⟨u,s,us,tu,sm,ss⟩ := original_prefix_exists (t := t) bm nw
      have rd := (prefixRead_at c sm ss bm xa (s₀ _ jS)).mpr read
      rcases (pass _ nw _ _ us tu sm ss _ xa _ rd).2 hz with
        ⟨i',i'w,_,code',got⟩|⟨_,a',_,_,iy',code',_⟩
      · have ie := c.injectBits _ _ i'w iw ((map_at c.bits code').trans (map_at c.bits code).symm)
        subst i'
        have inN := s₁ _ ((M.mem_succ _ _).mpr (.inr rfl))
        exact .inl ⟨i,(tu _ inN).mpr (got inN),ki,code⟩
      · exact (c.different _ _ iw (pair_domain c.idx iy').2
          ((map_at c.bits code).trans (map_at c.children code').symm)).elim
    · have aw := (pair_domain c.idx iy).2
      obtain ⟨n,nw,s₀,s₁⟩ := two_lengths jSw (M.laws.infinity.1.2 _ aw)
      obtain ⟨u,s,us,tu,sm,ss⟩ := original_prefix_exists (t := t) bm nw
      have rd := (prefixRead_at c sm ss bm xa (s₀ _ jS)).mpr read
      rcases (pass _ nw _ _ us tu sm ss _ xa _ rd).2 hz with
        ⟨i',i'w,_,code',_⟩|⟨y',a',y'a,_,iy',code',got⟩
      · exact (c.different _ _ i'w aw
          ((map_at c.bits code').trans (map_at c.children code).symm)).elim
      · have ae := c.injectChildren _ _ (pair_domain c.idx iy').2 aw
          ((map_at c.children code').trans (map_at c.children code).symm)
        have ye := c.idxInj _ _ y'a ya ((map_at c.idx iy').trans (ae.trans (map_at c.idx iy).symm))
        subst y'
        have yn : M.mem (M.app I y) n := (map_at c.idx iy).symm ▸
          s₁ _ ((M.mem_succ _ _).mpr (.inr rfl))
        have er : Read M I b y (M.app b (M.app I y)) := (read_at c bm ya).mpr rfl
        have trueY := got _ ((prefixRead_at c sm ss bm ya yn).mpr er)
        exact .inr ⟨y,a,ya,xy,iy,code,(read_at c bm ya).mpr trueY⟩

end IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
