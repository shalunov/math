import SmallSeq16410

/-! One constructible set for the objects, ordinal labels, term and
cylinder arguments used at every stage below the given ordinal. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
noncomputable section
namespace IU16410.Construct
open ZFCModel
namespace OrderBound
variable {M : ZFCModel.{0}} {X Y x y : M.obj}

theorem pair (h : InL M X) (a : M.mem x X) (b : M.mem y X) :
    M.mem (M.pair x y) (powL M X) := by
  refine (powL_iff _ _ _).mpr ⟨?_,inL_pair (inL_down h a) (inL_down h b)⟩
  intro z m
  rcases (M.laws.pair_spec _ _ _).mp m with rfl|rfl
  · exact a
  exact b

theorem expand (h : InL M X) :
    ∃ U, InL M U ∧ M.sub X U ∧
      ∀ x y, M.mem x X → M.mem y X → M.mem (M.ordered x y) U := by
  refine ⟨join M X (powL M (powL M X)),inL_union (inL_pair h (inL_power (inL_power h))),
    fun _ m => (join_iff M _ _ _).mpr (.inl m),?_⟩
  intro x y a b
  exact (join_iff M _ _ _).mpr (.inr (pair (inL_power h) (pair h a a) (pair h a b)))

theorem seq_mono (s : M.sub X Y) : M.sub (smallSeq M X) (smallSeq M Y) := by
  intro f hf
  obtain ⟨m,r⟩ := (smallSeq_iff _ _ _).mp hf
  exact (smallSeq_iff _ _ _).mpr ⟨⟨m.1,fun i hi => ⟨s _ (m.2 _ hi).1,(m.2 _ hi).2⟩⟩,r⟩

end OrderBound

theorem order_bound {M : ZFCModel.{0}} {a I : M.obj} (o : M.Ordinal a) (oi : M.Ordinal I)
    (le : M.sub a I) (wi : M.sub M.omega I)
    (ga : ∀ i r, M.mem i a → M.mem r (alg M (L M i) (smallSeq M (L M i))) → InL M r) :
    ∃ U, InL M U ∧ M.sub I U ∧ M.sub (L M a) U ∧
      (∀ i, M.mem i a → M.sub (terms M (L M i)) U ∧
        M.sub (alg M (L M i) (smallSeq M (L M i))) U) ∧
      (∀ i u v, M.mem i a → M.mem u (terms M (L M i)) → M.mem v (terms M (L M i)) →
        M.mem (M.ordered u v) U) ∧
      (∀ i u v, M.mem i a → M.mem u (alg M (L M i) (smallSeq M (L M i))) →
        M.mem v (alg M (L M i) (smallSeq M (L M i))) → M.mem (M.ordered u v) U) := by
  let B := join M I (L M I)
  have aI := L_subset o oi le
  have sub (i) (h : M.mem i a) : M.sub (L M i) (L M I) :=
    L_subset (ord_mem o h) oi (fun _ k => le _ (o.1 _ h _ k))
  have nat : M.sub M.omega B := fun _ h => (join_iff M _ _ _).mpr (.inl (wi _ h))
  have ib : M.sub I B := fun _ h => (join_iff M _ _ _).mpr (.inl h)
  have lb : M.sub (L M I) B := fun _ h => (join_iff M _ _ _).mpr (.inr h)
  obtain ⟨C,c,bc,args⟩ := OrderBound.expand (inL_union (inL_pair (inL_ordinal oi) (inL_level oi)))
  let D := join M C (powL M (smallSeq M (L M I)))
  have cd : M.sub C D := fun _ h => (join_iff M _ _ _).mpr (.inl h)
  have bd : M.sub B D := fun _ h => cd _ (bc _ h)
  have termsD (i) (h : M.mem i a) : M.sub (terms M (L M i)) D := by
    intro p hp
    apply cd
    rcases (terms_iff _ _ _).mp hp with ⟨n,k,rfl⟩|⟨x,k,rfl⟩
    · exact args _ _ (nat _ M.laws.infinity.1.1) (nat _ k)
    exact args _ _ (nat _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)) (lb _ (sub i h _ k))
  have algD (i) (h : M.mem i a) : M.sub (alg M (L M i) (smallSeq M (L M i))) D := by
    intro r hr
    have b := (M.laws.power_spec _ _).mp ((alg_iff M _ _ _).mp hr).1
    exact (join_iff M _ _ _).mpr (.inr ((powL_iff M _ _).mpr
      ⟨fun _ h' => OrderBound.seq_mono (sub i h) _ (b _ h'),ga i r h hr⟩))
  obtain ⟨U,u,du,pair⟩ := OrderBound.expand
    (inL_union (inL_pair c (inL_power (small_inL (inL_level oi)))))
  exact ⟨U,u,fun _ k => du _ (bd _ (ib _ k)),fun _ k => du _ (bd _ (lb _ (aI _ k))),
    fun i h => ⟨fun _ k => du _ (termsD i h _ k),fun _ k => du _ (algD i h _ k)⟩,
    fun i _ _ h k l => pair _ _ (termsD i h _ k) (termsD i h _ l),
    fun i _ _ h k l => pair _ _ (algD i h _ k) (algD i h _ l)⟩

end IU16410.Construct
