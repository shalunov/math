import IU844AtomOrder
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c n s x y : M} {R : M → M → Prop}
set_option maxHeartbeats 18600000

def LocallyBounded (w c : M) (R : M → M → Prop) : Prop :=
  ∀ r, r ∈ᵐ c → ∃ i j, i ∈ᵐ w ∧ j ∈ᵐ w ∧
    ∀ t k, t ∈ᵐ c → PrefixEq r t i → R t k → k ∈ᵐ j

def LargeRange (w c : M) (R : M → M → Prop) (n s : M) : Prop :=
  ∀ j, j ∈ᵐ w → ∃ t k, t ∈ᵐ c ∧ PrefixEq s t n ∧ R t k ∧ ¬ k ∈ᵐ j

def LargeChild (w c : M) (R : M → M → Prop) (n s a : M) : Prop :=
  ∀ j, j ∈ᵐ w → ∃ t k, t ∈ᵐ c ∧ PrefixEq s t n ∧ App t n a ∧ R t k ∧ ¬ k ∈ᵐ j

theorem ZF.upper (zf : ZF M) (hw : Omega w) (hx : x ∈ᵐ w) (hy : y ∈ᵐ w) :
    ∃ j, j ∈ᵐ w ∧ Sub x j ∧ Sub y j := by
  rcases zf.comparable hw hx hy with le|le
  · exact ⟨y,hy,le,.refl _⟩
  · exact ⟨x,hx,.refl _,le⟩

theorem LargeRange.child (h : LargeRange w c R n s) (zf : ZF M)
    (hw : Omega w) (hc : Cantor w c) (hn : n ∈ᵐ w) :
    ∃ a, a ∈ᵐ w ∧ LargeChild w c R n s a := by
  obtain ⟨b,⟨z,o,ez,so,sb⟩,cb⟩ := hc
  have zw := zf.zmem hw ez
  have ow := zf.smem hw zw so
  by_contra no
  have nz : ¬ LargeChild w c R n s z := fun a => no ⟨z,zw,a⟩
  have no' : ¬ LargeChild w c R n s o := fun a => no ⟨o,ow,a⟩
  unfold LargeChild at nz no'
  obtain ⟨i,ni⟩ := not_forall.mp nz
  obtain ⟨hi,ni⟩ := not_imp.mp ni
  obtain ⟨j,nj⟩ := not_forall.mp no'
  obtain ⟨hj,nj⟩ := not_imp.mp nj
  obtain ⟨u,hu,iu,ju⟩ := zf.upper hw hi hj
  obtain ⟨t,k,tc,ep,r,ku⟩ := h u hu
  obtain ⟨a,ta⟩ := ((cb t).1 tc).1.total hn
  rcases (sb a).1 (((cb t).1 tc).2 n a hn ta) with ao|rfl
  · have az := ((so a).1 ao).elim (fun e => absurd e (ez _)) id
    exact ni ⟨t,k,tc,ep,az ▸ ta,r,fun l => ku (iu k l)⟩
  · exact nj ⟨t,k,tc,ep,ta,r,fun l => ku (ju k l)⟩

theorem LocallyBounded.uniform (lb : LocallyBounded w c R) (zf : ZF M)
    (hw : Omega w) (hc : Cantor w c) (dr : Internal₂ R) :
    ∃ j, j ∈ᵐ w ∧ ∀ t k, t ∈ᵐ c → R t k → k ∈ᵐ j := by
  by_contra no
  have d : Internal₃ (LargeChild w c R) := by
    intro α x y a hx hy ha
    unfold LargeChild
    repeat' first | apply dr | apply FO.pref | in_step
  obtain ⟨p,mp,mv⟩ := zf.selectRun hw d
  have dp : PredD (fun v : Fin 1 → M => LargeRange w c R (v 0) p) := by
    unfold LargeRange
    repeat' first | apply dr | apply FO.pref | in_step
  have large : ∀ i, i ∈ᵐ w → LargeRange w c R i p := by
    refine zf.inductionOn hw (fun i => LargeRange w c R i p) dp ?_ ?_
    · intro e he j hj
      by_contra bad
      apply no
      refine ⟨j,hj,fun t k tc rk => ?_⟩
      by_contra nk
      exact bad ⟨t,k,tc,fun i hi => absurd hi (he i),rk,nk⟩
    · intro i j hi sj ih
      obtain ⟨s,ms,ep⟩ := zf.initial mp (zf.natSub hw hi)
      obtain ⟨a,pa⟩ := mp.1.total hi
      have lr : LargeRange w c R i s := by
        intro k hk
        obtain ⟨t,l,tc,e,r,ne⟩ := ih k hk
        exact ⟨t,l,tc,ep.trans e,r,ne⟩
      have branch := mv i s a hi ms ep pa (lr.child zf hw hc hi)
      intro k hk
      obtain ⟨t,l,tc,e,ta,r,ne⟩ := branch k hk
      exact ⟨t,l,tc,(ep.symm.trans e).succ sj mp.1 (hc.graph tc) pa ta,r,ne⟩
  have pc : p ∈ᵐ c := by
    obtain ⟨b,_,cb⟩ := hc
    refine (cb p).2 ⟨mp.1,?_⟩
    intro i k hi pk
    obtain ⟨j,sj,hj⟩ := hw.1.2 i hi
    obtain ⟨t,_,tc,e,_⟩ := large j hj i hi
    exact ((cb t).1 tc).2 i k hi ((e i sj.mem k).1 pk)
  obtain ⟨i,j,hi,hj,b⟩ := lb p pc
  obtain ⟨t,k,tc,e,r,ne⟩ := large i hi j hj
  exact ne (b t k tc e r)

end IU844
