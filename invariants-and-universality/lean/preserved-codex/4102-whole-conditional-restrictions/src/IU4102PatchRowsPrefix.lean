import IU4102PatchRowsReset
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W z₀ k i j U T U₀ U₁ r m n b c d x y f g h σ τ ρ α β : V}
variable {c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ f₀ f₁ g₀ g₁ h₀ h₁ : V}
variable {priv₀ priv₁ local₀ local₁ mult : Prop}
variable {part : V → V → Prop}

def ParentsStill (w a L W T r m : V) : Prop :=
  ∀ s x, PhysicalParent w a L W r m s x → rel T s x x

/-- The new bank agrees with the prescribed action on the lower prefix.
At the three designated ranks it fixes precisely the slots whose parent
is fixed, including parentless slots. -/
structure PrefixPatch (w a L W k i j T U : V) : Prop where
  below : BankBelow U T k
  fixed : ∀ r m n, r = k ∨ r = i ∨ r = j → rel U r m n →
    (m = n ↔ ParentsStill w a L W T r m)
  above : AboveDigits a L W j U

theorem TreeAction.parentsStill (H : ZF V) (trees : AddressTrees w a L W)
    (per : TreeAction w a L W U) (mn : rel U r m n) :
    Siblings w a L W r m n ↔ ParentsStill w a L W U r m := by
  have ra := (per.types mn).1
  constructor
  · intro sib s x p
    obtain ⟨y,xy⟩ := per.defined (trees.height.1 _ ra _ (trees.parentType p).1)
      (trees.parentType p).2.1
    have eq := (physicalParentUnique H trees.nats trees.ladders trees.spaced trees.words
      ((per.parent _ _ _ _ _ _ mn xy).mp p) ((sib _ _).mp p)).2
    exact eq ▸ xy
  intro still s x
  refine ⟨fun p => (per.parent _ _ _ _ _ _ mn (still _ _ p)).mp p,fun q => ?_⟩
  obtain ⟨y,yx⟩ := per.ontoAt (trees.height.1 _ ra _ (trees.parentType q).1)
    (trees.parentType q).2.1
  have p := (per.parent _ _ _ _ _ _ mn yx).mpr q
  exact per.single (still _ _ p) yx ▸ p

theorem ActiveRows.prefixPatch (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (ki : succ k i) (ij : succ i j)
    (per : TreeAction w a L W U) (low : BankBelow U T k)
    (one : InertRow w a L W T k f) (two : InertRow w a L W T i g)
    (three : InertRow w a L W T j h) (rows : ActiveRows a L W k i j U f g h) :
    PrefixPatch w a L W k i j T U := by
  refine ⟨low,?_,rows.above⟩
  intro r m n active mn
  have here (s x : V) (p : PhysicalParent w a L W r m s x) : s ∈ k :=
    trees.activeParentBelow H zz tr ki ij (per.types mn).1 active p
  have still : ParentsStill w a L W U r m ↔ ParentsStill w a L W T r m :=
    ⟨fun a s x p => (low s (here s x p) x x).mp (a _ _ p),
      fun a s x p => (low s (here s x p) x x).mpr (a _ _ p)⟩
  rw [← still,← per.parentsStill H trees mn]
  refine ⟨fun eq => eq ▸ Siblings.refl,?_⟩
  rcases active with rfl|rfl|rfl
  · exact one.fixed _ _ (rows.first _ _ mn)
  · exact two.fixed _ _ (rows.second _ _ mn)
  exact three.fixed _ _ (rows.third _ _ mn)

theorem TreeAction.inertShared (H : ZF V) (trees : AddressTrees w a L W) (ad : AD w)
    (per : TreeAction w a L W T) (ka : k ∈ a)
    (left : SharedLabels w a L W k c₀ priv₀) (right : SharedLabels w a L W k c₁ priv₁) :
    ∃ f₀ f₁, InertRow w a L W T k f₀ ∧ InertRow w a L W T k f₁ ∧
      RowRespects f₀ f₁ (SharedIndex c₀ c₁) (SharedIndex c₀ c₁) ∧
      RowRespects f₀ f₀ (SharedIndex c₀ c₀) (SharedIndex c₀ c₀) ∧
      RowRespects f₁ f₁ (SharedIndex c₁ c₁) (SharedIndex c₁ c₁) := by
  obtain ⟨b,bw,_⟩ := trees.nats.1.1
  obtain ⟨_,_,l,r,p,q,h,_⟩ := per.crossShared H trees ad ka left right left right bw
  obtain ⟨f₀,u⟩ := l.reset H trees per ka
  obtain ⟨f₁,v⟩ := r.reset H trees per ka
  exact ⟨f₀,f₁,u.inert l,v.inert r,
    p.reset H trees per ka l r u v (fun _ _ => SharedIndex.sameParent left right),
    q.reset H trees per ka l l u u (fun _ _ => SharedIndex.sameParent left left),
    h.reset H trees per ka r r v v (fun _ _ => SharedIndex.sameParent right right)⟩

theorem TreeAction.inertMembers (H : ZF V) (trees : AddressTrees w a L W) (ad : AD w)
    (per : TreeAction w a L W T)
    (left : PairSide w a L W k i j c₀ p₀ q₀ e₀ priv₀ local₀)
    (right : PairSide w a L W k i j c₁ p₁ q₁ e₁ priv₁ local₁) :
    ∃ g₀ g₁, InertRow w a L W T i g₀ ∧ InertRow w a L W T i g₁ ∧
      RowRespects g₀ g₀ (InGroup p₀) (InGroup p₀) ∧
      RowRespects g₁ g₁ (InGroup p₁) (InGroup p₁) ∧
      RowRespects g₀ g₁ (MemberPair p₀ p₁ q₀ q₁) (MemberPair p₀ p₁ q₀ q₁) ∧
      RowRespects g₀ g₀ (MemberPair p₀ p₀ q₀ q₀) (MemberPair p₀ p₀ q₀ q₀) ∧
      RowRespects g₁ g₁ (MemberPair p₁ p₁ q₁ q₁) (MemberPair p₁ p₁ q₁ q₁) := by
  by_cases ia : i ∈ a
  · obtain ⟨b,bw,_⟩ := trees.nats.1.1
    obtain ⟨_,_,l,r,p,q,h,h₀,h₁,_⟩ := per.crossMembers H trees ad ia left right left right bw
    obtain ⟨g₀,u⟩ := l.reset H trees per ia
    obtain ⟨g₁,v⟩ := r.reset H trees per ia
    exact ⟨g₀,g₁,u.inert l,v.inert r,
      p.reset H trees per ia l l u u (fun _ _ => InGroup.sameParent left.classes),
      q.reset H trees per ia r r v v (fun _ _ => InGroup.sameParent right.classes),
      h.reset H trees per ia l r u v (fun _ _ => MemberPair.sameParent left.classes
        right.classes left.sharedClasses right.sharedClasses),
      h₀.reset H trees per ia l l u u (fun _ _ => MemberPair.sameParent left.classes
        left.classes left.sharedClasses left.sharedClasses),
      h₁.reset H trees per ia r r v v (fun _ _ => MemberPair.sameParent right.classes
        right.classes right.sharedClasses right.sharedClasses)⟩
  obtain ⟨f,_,fixed⟩ := identityRow H w
  exact ⟨f,f,fixedRowInert ia fixed,fixedRowInert ia fixed,
    fixedRowRespects fixed _,fixedRowRespects fixed _,fixedRowRespects fixed _,
    fixedRowRespects fixed _,fixedRowRespects fixed _⟩

theorem TreeAction.inertExtra (H : ZF V) (trees : AddressTrees w a L W) (ad : AD w)
    (per : TreeAction w a L W T) (lab : ClassLabels w a L W j f mult) :
    ∃ h, InertRow w a L W T j h ∧ RowRespects h h (InGroup f) (InGroup f) := by
  by_cases ja : j ∈ a
  · obtain ⟨b,bw,_⟩ := trees.nats.1.1
    obtain ⟨_,l,p,_⟩ := per.crossExtra H trees ad ja lab lab bw
    obtain ⟨h,u⟩ := l.reset H trees per ja
    exact ⟨h,u.inert l,p.reset H trees per ja l l u u (fun _ _ => InGroup.sameParent lab)⟩
  obtain ⟨h,_,fixed⟩ := identityRow H w
  exact ⟨h,fixedRowInert ja fixed,fixedRowRespects fixed _⟩

/-- Extend any prescribed lower action simultaneously on both sides.
Only the parent fibres that actually move are renumbered. -/
theorem TreeAction.jointPrefix (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (ki : succ k i) (ij : succ i j) (ka : k ∈ a) (ad : AD w)
    (per : TreeAction w a L W T)
    (left : PairSide w a L W k i j c₀ p₀ q₀ e₀ priv₀ local₀)
    (right : PairSide w a L W k i j c₁ p₁ q₁ e₁ priv₁ local₁) :
    ∃ U₀ U₁, JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁ ∧
      PrefixPatch w a L W k i j T U₀ ∧ PrefixPatch w a L W k i j T U₁ := by
  obtain ⟨f₀,f₁,a₀,a₁,co,co₀,co₁⟩ := per.inertShared H trees ad ka left.common right.common
  obtain ⟨g₀,g₁,b₀,b₁,gr₀,gr₁,mb,mb₀,mb₁⟩ := per.inertMembers H trees ad left right
  obtain ⟨h₀,d₀,ex₀⟩ := per.inertExtra H trees ad left.extra
  obtain ⟨h₁,d₁,ex₁⟩ := per.inertExtra H trees ad right.extra
  have fit : PatchRespects c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ f₀ f₁ g₀ g₁ h₀ h₁ :=
    ⟨co,co₀,co₁,gr₀,gr₁,mb,mb₀,mb₁,ex₀,ex₁⟩
  obtain ⟨U₀,U₁,pair',low,low',x,y⟩ := fit.joint H trees zz tr ki ij ka per
    a₀.fit a₁.fit b₀.fit b₁.fit d₀.fit d₁.fit
  exact ⟨U₀,U₁,pair',
    x.prefixPatch H trees zz tr ki ij pair'.left low a₀ b₀ d₀,
    y.prefixPatch H trees zz tr ki ij pair'.right low' a₁ b₁ d₁⟩

#print axioms TreeAction.parentsStill
#print axioms ActiveRows.prefixPatch
#print axioms TreeAction.inertShared
#print axioms TreeAction.inertMembers
#print axioms TreeAction.inertExtra
#print axioms TreeAction.jointPrefix
end IU4102.Native
