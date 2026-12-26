import InternalRecursion16412

/-! Closing a set under an internally specified step. The two uses
are finitary subgroup closure up to ω and countable closure up to ω₁. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {I X t k r U i : M.obj}

def Slice (N : ZFCModel.{u}) (X t i A : N.obj) :=
  ∀ z, N.mem z A ↔ N.mem z X ∧ N.atPair t i z

theorem slice_exists (N : ZFCModel.{u}) (X t i : N.obj) : ∃ A, Slice N X t i A :=
  N.cut X (push t (N.env i)) (fun s => N.atPair (s 1) (s 2) (s 0)) (by sets16410)

theorem prefix_bound (hk : M.InfiniteCard k) (hi : M.AtMost i k) (hU : Prefix M X r i U)
    (hs : ∀ j, M.mem j i → ∀ A, Slice M X r j A → M.AtMost A k) :
    M.AtMost U k := by
  apply cover_bound (M := M) (r := r) hk hi
  · exact fun _ hx => ((hU _).mp hx).2
  · intro j hj B hB
    apply hs j hj B
    intro z
    rw [hB z,hU z]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,j,hj,h.2⟩,h.2⟩⟩

structure Hull (N : ZFCModel.{u}) (I X t r U : N.obj) : Prop where
  prefixAll : Prefix N X r I U
  step : ∀ i, N.mem i I → ∀ A, Prefix N X r i A →
    ∀ z, N.mem z X → (N.atPair r i z ↔ N.atPair t A z)

theorem build_hull (ho : M.Ordinal I) (hk : M.InfiniteCard k) (hi : M.AtMost I k)
    (hs : ∀ A, M.sub A X → M.AtMost A k → ∀ B, Slice M X t A B → M.AtMost B k) :
    ∃ r U, Hull M I X t r U ∧ M.AtMost U k := by
  obtain ⟨D,hD⟩ := M.cartesian I (M.power X)
  obtain ⟨f,hf⟩ := M.relate D X (M.env t)
    (fun s => ∃ i A, s 0 = M.ordered i A ∧ M.atPair (s 2) A (s 1)) (by sets16410)
  obtain ⟨R,hR⟩ := recursive_rows (M := M) ho X f
  obtain ⟨U,hU⟩ := make_prefix M X R I
  have H : Hull M I X t R U := by
    refine ⟨hU,?_⟩
    intro i hit A ha z hz
    obtain ⟨B,hb,step⟩ := hR i hit
    obtain rfl := ha.unique hb
    have h := (hD _).mpr ⟨i,A,hit,(M.laws.power_spec _ _).mpr ha.sub,rfl⟩
    refine (step _ hz).trans ?_
    constructor
    · intro e
      obtain ⟨j,V,eq,he⟩ := (hf.2 _ _ h hz).mp (at_mul e)
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
      exact he
    · intro e
      exact ⟨_,rfl,(hf.2 _ _ h hz).mpr ⟨i,A,rfl,e⟩⟩
  refine ⟨R,U,H,prefix_bound hk hi hU ?_⟩
  obtain ⟨B,hB⟩ := M.cut I (push X (push R (M.env k)))
    (fun s => ∃ A, Slice M (s 1) (s 2) (s 0) A ∧ ¬ M.AtMost A (s 3))
    (by unfold Slice; sets16410)
  change ∀ j, M.mem j B ↔ M.mem j I ∧ ∃ A, Slice M X R j A ∧ ¬ M.AtMost A k at hB
  intro j hj Y hY
  by_contra hn
  obtain ⟨l,hl,hmin⟩ := M.laws.foundation B
    (nonempty_set (M := M) ((hB j).mpr ⟨hj,Y,hY,hn⟩))
  obtain ⟨hit,Z,hZ,no⟩ := (hB l).mp hl
  obtain ⟨A,ha⟩ := make_prefix M X R l
  have hlk := trans (M := M) (sub_bound (M := M) (ho.1 _ hit)) hi
  have ha' := prefix_bound (M := M) hk hlk ha (fun n h R' e => Classical.byContradiction
    fun bad => hmin n h ((hB n).mpr ⟨ho.1 _ hit _ h,R',e,bad⟩))
  exact no (hs _ ha.sub ha' Z fun z =>
    (hZ _).trans (and_congr_right fun hz => H.step _ hit _ ha _ hz))

theorem Hull.stage (H : Hull M I X t r U) (hi : M.mem i I) :
    ∃ A, Prefix M X r i A ∧ ∀ z, M.mem z X → M.atPair t A z → M.mem z U := by
  obtain ⟨A,hA⟩ := make_prefix M X r i
  exact ⟨A,hA,fun z hz e => (H.prefixAll _).mpr
    ⟨hz,_,hi,(H.step _ hi _ hA _ hz).mpr e⟩⟩

theorem Hull.two (H : Hull M I X t r U) (hi : M.InfiniteCard I)
    {x y} (hx : M.mem x U) (hy : M.mem y U) :
    ∃ A, M.sub A X ∧ M.mem x A ∧ M.mem y A ∧
      ∀ z, M.mem z X → M.atPair t A z → M.mem z U := by
  obtain ⟨h₁,a,ha,e⟩ := (H.prefixAll x).mp hx
  obtain ⟨h₂,b,hb,d⟩ := (H.prefixAll y).mp hy
  have o := hi.1.1
  obtain ⟨i,hit,hai,hbi⟩ : ∃ i, M.mem i I ∧ M.mem a i ∧ M.mem b i := by
    rcases o.2.2 _ _ ha hb with h|h|h
    · obtain ⟨i,t,q⟩ := larger (M := M) hi ha
      exact ⟨i,t,q,h ▸ q⟩
    · obtain ⟨i,t,q⟩ := larger (M := M) hi hb
      exact ⟨i,t,o.2.1 _ t _ q _ h,q⟩
    · obtain ⟨i,t,q⟩ := larger (M := M) hi ha
      exact ⟨i,t,q,o.2.1 _ t _ q _ h⟩
  obtain ⟨A,hA,h⟩ := H.stage hit
  exact ⟨A,hA.sub,(hA _).mpr ⟨h₁,_,hai,e⟩,(hA _).mpr ⟨h₂,_,hbi,d⟩,h⟩

theorem Hull.countable (H : Hull M M.omegaOne X t r U) {S}
    (hs : M.sub S U) (hc : M.AtMost S M.omega) :
    ∃ A, M.sub A X ∧ M.sub S A ∧ ∀ z, M.mem z X → M.atPair t A z → M.mem z U := by
  have o := M.laws.omegaOne_spec
  by_cases ne : ∃ x, M.mem x S
  · obtain ⟨g,hg,onto⟩ := onto_of_small (M := M) hc ne
    obtain ⟨d,hd⟩ := M.relate M.omega M.omegaOne (push g (M.env r))
      (fun s => ∃ x, M.atPair (s 2) (s 0) x ∧ M.atPair (s 3) (s 1) x) (by sets16410)
    obtain ⟨f,hf,p⟩ := select hd (by
      intro n hn
      obtain ⟨j,hj,e⟩ := ((H.prefixAll _).mp (hs _ (hg.2 _ hn).1)).2
      exact ⟨j,hj,_,(hg.2 _ hn).2,e⟩)
    have q : ∃ i, M.mem i M.omegaOne ∧ ∀ n, M.mem n M.omega → M.mem (M.app f n) i := by
      by_contra hn
      apply M.regular_one.2.2 _ o.2.1
      refine ⟨f,hf,?_⟩
      intro i hi
      by_contra bad
      apply hn
      refine ⟨i,hi,?_⟩
      intro n hit
      rcases o.1.1.2.2 _ _ hi (hf.2 _ hit).1 with h|h|h
      · exact (bad ⟨n,hit,.inl h⟩).elim
      · exact (bad ⟨n,hit,.inr h⟩).elim
      · exact h
    obtain ⟨i,hi,bound⟩ := q
    obtain ⟨A,hA,h⟩ := H.stage hi
    refine ⟨A,hA.sub,?_,h⟩
    intro x hx
    obtain ⟨n,hn,rfl⟩ := onto _ hx
    obtain ⟨y,gy,ey⟩ := p _ hn
    have e : M.app g n = y := map_at hg gy
    subst y
    exact (hA _).mpr ⟨H.prefixAll.sub _ (hs _ hx),_,bound _ hn,ey⟩
  · obtain ⟨A,hA,h⟩ := H.stage o.2.1
    exact ⟨A,hA.sub,fun x hx => (ne ⟨x,hx⟩).elim,h⟩

end IU16410.Spectrum
