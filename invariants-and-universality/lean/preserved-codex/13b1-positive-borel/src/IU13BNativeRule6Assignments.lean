import IU13BNativeRule6Claim65

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock
variable {V : ZFCModel.{0}}

private def rule6Tail (V : ZFCModel.{0}) (f i β d z x : V.obj) : Prop :=
  (V.mem z i ∧ ∃ a, V.atPair f z a ∧ x = V.ordered z a) ∨
  (z = i ∧ x = β) ∨ (¬ V.mem z i ∧ ¬ z = i ∧ x = d)

private def rule6Slot (V : ZFCModel.{0}) (Ω Zero Tree f i β d j x : V.obj) : Prop :=
  (j = Zero ∧ x = Tree) ∨ ∃ z, V.mem z Ω ∧ j = V.succ z ∧ rule6Tail V f i β d z x

private theorem rule6_slot_succ {Tree f i β d z x : V.obj} (zw : V.mem z V.omega) :
    rule6Slot V V.omega V.empty Tree f i β d (V.succ z) x ↔ rule6Tail V f i β d z x := by
  constructor
  · rintro (⟨eq,_⟩ | ⟨y,yw,eq,h⟩)
    · exact (V.succ_ne _ eq).elim
    · exact (V.succ_inj zw yw eq).symm ▸ h
  · exact fun h => .inr ⟨z,zw,rfl,h⟩

/-- Construct the full assignment directly inside the model, even when
the branch is internally finite of nonstandard length. The graph is
not assumed to lie in U. Only its values must lie there. -/
theorem native_rule6_assignment_with_padding
    {Tree f i β k Γ U d : V.obj}
    (iw : V.mem i V.omega) (fm : V.Map f k Γ) (ik : V.sub i k)
    (tree : V.mem Tree U) (pairs : ∀ j, V.mem j i → V.mem (V.ordered j (V.app f j)) U)
    (rank : V.mem β U) (pad : V.mem d U) :
    ∃ g, V.Map g V.omega U ∧ NativeRule6Tuple V Tree f i β g ∧
      ∀ j, V.mem j V.omega → ¬ V.mem j (V.succ (V.succ i)) → V.atPair g j d := by
  obtain ⟨g,r⟩ := V.relate V.omega U
    (push V.omega (push V.empty (push Tree (push f (push i (push β (V.env d)))))))
    (fun s => rule6Slot V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0) (s 1))
    (by unfold rule6Slot rule6Tail; sets16410)
  change V.Rel V.omega U g (rule6Slot V V.omega V.empty Tree f i β d) at r
  have tail (z : V.obj) :
      ∃ x, V.mem x U ∧ rule6Tail V f i β d z x ∧ ∀ y, rule6Tail V f i β d z y → y = x := by
    by_cases zi : V.mem z i
    · refine ⟨_,pairs _ zi,.inl ⟨zi,_,(fm.2 _ (ik _ zi)).2,rfl⟩,?_⟩
      rintro y (⟨_,a,fa,rfl⟩ | ⟨eq,_⟩ | ⟨nz,_,_⟩)
      · rw [map_at fm fa]
      · subst z
        exact (not_self V i zi).elim
      · exact (nz zi).elim
    by_cases eq : z = i
    · exact ⟨β,rank,.inr (.inl ⟨eq,rfl⟩),fun _ h =>
        h.elim (fun h => (zi h.1).elim) (fun h => h.elim And.right (fun h => (h.2.1 eq).elim))⟩
    exact ⟨d,pad,.inr (.inr ⟨zi,eq,rfl⟩),fun _ h =>
      h.elim (fun h => (zi h.1).elim)
        (fun h => h.elim (fun h => (eq h.1).elim) (fun h => h.2.2))⟩
  have gm := (r.map (by
    intro j jw
    rcases V.pred j jw with rfl | ⟨z,zw,rfl⟩
    · exact ⟨Tree,tree,.inl ⟨rfl,rfl⟩,fun _ _ h =>
        h.elim And.right (fun ⟨_,_,eq,_⟩ => (V.succ_ne _ eq.symm).elim)⟩
    obtain ⟨x,xu,hx,uniq⟩ := tail z
    exact ⟨x,xu,(rule6_slot_succ zw).mpr hx,
      fun _ _ h => uniq _ ((rule6_slot_succ zw).mp h)⟩)).1
  have sw := V.laws.infinity.1.2 _ iw
  have qw := V.laws.infinity.1.2 _ sw
  refine ⟨g,gm,⟨(r.2 _ _ V.laws.infinity.1.1 tree).mpr (.inl ⟨rfl,rfl⟩),?_,
    (r.2 _ _ sw rank).mpr ((rule6_slot_succ iw).mpr (.inr (.inl ⟨rfl,rfl⟩)))⟩,?_⟩
  · intro j a ji hit
    have jw := V.omega_ord.1 _ iw _ ji
    have bound : V.mem (V.ordered j a) U := by rw [← map_at fm hit]; exact pairs _ ji
    exact (r.2 _ _ (V.laws.infinity.1.2 _ jw) bound).mpr
      ((rule6_slot_succ jw).mpr (.inl ⟨ji,a,hit,rfl⟩))
  · intro j jw outside
    apply (r.2 _ _ jw pad).mpr
    rcases V.pred j jw with rfl | ⟨z,zw,rfl⟩
    · rcases V.omega_ord.2.2 _ _ V.laws.infinity.1.1 qw with e | h | h
      · exact (V.succ_ne _ e.symm).elim
      · exact (outside h).elim
      · exact (V.laws.empty_spec _ h).elim
    apply (rule6_slot_succ zw).mpr
    refine .inr (.inr ⟨?_,?_,rfl⟩)
    · intro zi
      rcases V.omega_ord.2.2 _ _ (V.laws.infinity.1.2 _ zw) sw with e | h | h
      · exact outside ((V.mem_succ _ _).mpr (.inr e))
      · exact outside ((V.mem_succ _ _).mpr (.inl h))
      · rcases (V.mem_succ _ _).mp h with h | h
        · exact not_self V z (V.omega_ord.2.1 _ zw _ h _ ((V.mem_succ _ _).mpr (.inl zi)))
        · exact not_self V (V.succ i) (h.symm ▸ ((V.mem_succ _ _).mpr (.inl zi)))
    · rintro rfl
      exact outside ((V.mem_succ _ _).mpr (.inr rfl))

/-- The same finite f supplies both environments for Claim 6.5.
The arbitrary padding can be chosen independently at the two ranks.
When no padding is prescribed, β itself is an available default. -/
theorem native_rule6_claim65_assignments_with_padding
    {Tree f i β Γ Low High d₀ d₁ : V.obj}
    (iw : V.mem i V.omega) (fm : V.Map f (V.succ i) Γ)
    (incl : V.sub Low High) (tree : V.mem Tree Low)
    (pairs : ∀ j, V.mem j (V.succ i) → V.mem (V.ordered j (V.app f j)) Low)
    (rank : V.mem β Low) (pad₀ : V.mem d₀ High) (pad₁ : V.mem d₁ Low) :
    ∃ g h, V.Map g V.omega High ∧ V.Map h V.omega Low ∧
      NativeRule6Tuple V Tree f i β g ∧ NativeRule6Tuple V Tree f (V.succ i) β h ∧
      (∀ j, V.mem j V.omega → ¬ V.mem j (V.succ (V.succ i)) → V.atPair g j d₀) ∧
      (∀ j, V.mem j V.omega → ¬ V.mem j (V.succ (V.succ (V.succ i))) → V.atPair h j d₁) := by
  have isub : V.sub i (V.succ i) := fun _ hi => (V.mem_succ _ _).mpr (.inl hi)
  obtain ⟨g,gm,old,gp⟩ := native_rule6_assignment_with_padding iw fm isub (incl _ tree)
    (fun j ji => incl _ (pairs j (isub _ ji))) (incl _ rank) pad₀
  obtain ⟨h,hm,new,hp⟩ := native_rule6_assignment_with_padding
    (V.laws.infinity.1.2 _ iw) fm (fun _ h => h) tree pairs rank pad₁
  exact ⟨g,h,gm,hm,old,new,gp,hp⟩

theorem native_rule6_claim65_assignments
    {Tree f i β Γ Low High : V.obj}
    (iw : V.mem i V.omega) (fm : V.Map f (V.succ i) Γ)
    (incl : V.sub Low High) (tree : V.mem Tree Low)
    (pairs : ∀ j, V.mem j (V.succ i) → V.mem (V.ordered j (V.app f j)) Low)
    (rank : V.mem β Low) :
    ∃ g h, V.Map g V.omega High ∧ V.Map h V.omega Low ∧
      NativeRule6Tuple V Tree f i β g ∧ NativeRule6Tuple V Tree f (V.succ i) β h := by
  obtain ⟨g,h,gm,hm,old,new,_,_⟩ :=
    native_rule6_claim65_assignments_with_padding iw fm incl tree pairs rank (incl _ rank) rank
  exact ⟨g,h,gm,hm,old,new⟩

/-- Specialize to the two rows of a genuine cumulative hierarchy.
The first two hypotheses are exactly the projections of levels.
Membership of the actual arguments at β+1 suffices. -/
theorem native_rule6_claim65_at_levels
    {Tree f i β Γ Rank Ranks : V.obj}
    (mapped : ∃ B, V.Map Rank Ranks B)
    (levelsRead : ∀ a, V.mem a Ranks → ∀ x, V.mem x (V.app Rank a) ↔
      ∃ b, V.mem b a ∧ V.sub x (V.app Rank b))
    (νr : V.mem (V.succ β) Ranks) (ηr : V.mem (V.succ (V.succ (V.succ β))) Ranks)
    (iw : V.mem i V.omega) (fm : V.Map f (V.succ i) Γ)
    (tree : V.mem Tree (V.app Rank (V.succ β)))
    (pairs : ∀ j, V.mem j (V.succ i) →
      V.mem (V.ordered j (V.app f j)) (V.app Rank (V.succ β)))
    (rank : V.mem β (V.app Rank (V.succ β))) :
    let ν := V.succ β
    let η := V.succ (V.succ ν)
    V.atPair Rank ν (V.app Rank ν) ∧ V.atPair Rank η (V.app Rank η) ∧
    V.sub (V.app Rank ν) (V.app Rank η) ∧
    ∃ g h, V.Map g V.omega (V.app Rank η) ∧ V.Map h V.omega (V.app Rank ν) ∧
      NativeRule6Tuple V Tree f i β g ∧ NativeRule6Tuple V Tree f (V.succ i) β h := by
  intro ν η
  obtain ⟨_,rm⟩ := mapped
  have incl : V.sub (V.app Rank ν) (V.app Rank η) := by
    intro x hx
    obtain ⟨a,an,xa⟩ := (levelsRead _ νr _).mp hx
    exact (levelsRead _ ηr _).mpr ⟨a,(V.mem_succ _ _).mpr
      (.inl ((V.mem_succ _ _).mpr (.inl an))),xa⟩
  exact ⟨(rm.2 _ νr).2,(rm.2 _ ηr).2,incl,
    native_rule6_claim65_assignments iw fm incl tree pairs rank⟩

/-- A dcp applied to the very same assignment keeps the tree and the
branch pairs. Their individual rank bounds suffice for a value bound
even though they need not bound the rank of the graph. -/
theorem native_rule6_kept_values
    {Tree f k β Γ Low Upper h : V.obj}
    (kw : V.mem k V.omega) (fm : V.Map f k Γ)
    (hm : V.Map h V.omega Upper) (read : NativeRule6Tuple V Tree f k β h)
    (tree : V.mem Tree Low)
    (pairs : ∀ j, V.mem j k → V.mem (V.ordered j (V.app f j)) Low) :
    ∀ j, V.mem j (V.succ k) → V.mem (V.app h j) Low := by
  intro j jk
  rcases V.pred _ (V.omega_ord.1 _ (V.laws.infinity.1.2 _ kw) _ jk) with rfl | ⟨z,_,rfl⟩
  · rw [map_at hm read.1]
    exact tree
  have zs : V.mem z (V.succ z) := (V.mem_succ _ _).mpr (.inr rfl)
  have zk : V.mem z k := by
    rcases (V.mem_succ _ _).mp jk with lt | eq
    · exact V.omega_ord.2.1 _ kw _ lt _ zs
    · exact eq ▸ zs
  rw [map_at hm (read.2.1 _ _ zk (fm.2 _ zk).2)]
  exact pairs _ zk

end IU13B1.RankClock
