import IU4102CrossLift
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W k i j U b σ τ ρ α β c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁
  c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' : V}
variable {priv₀ priv₁ local₀ local₁ many : Prop}

theorem CrossSharedCodes.respects (old : maps c₀ w w) (new' : maps c₀' w w)
    (per : SlotPermutation w ρ) (left : CrossSharedCodes c₀ c₀' σ ρ)
    (right : CrossSharedCodes c₁ c₁' τ ρ) :
    RowRespects σ τ (SharedIndex c₀ c₁) (SharedIndex c₀' c₁') := by
  intro m n r s mn rs
  constructor
  · rintro ⟨x,xm,xr⟩
    obtain ⟨y,xy⟩ := total per.1 (typed old xm).1
    exact ⟨y,(left _ _ _ _ mn xy).mp xm,(right _ _ _ _ rs xy).mp xr⟩
  rintro ⟨y,yn,ys⟩
  obtain ⟨x,xy⟩ := per.2.2 y (typed new' yn).1
  exact ⟨x,(left _ _ _ _ mn xy).mpr yn,(right _ _ _ _ rs xy).mpr ys⟩

theorem CrossClassCodes.respects (old : maps p₀ w w) (new' : maps p₀' w w)
    (per : SlotPermutation w α) (codes : CrossClassCodes p₀ p₀' σ α) :
    RowRespects σ σ (InGroup p₀) (InGroup p₀') := by
  intro m n r s mn rs
  constructor
  · rintro ⟨x,mx,rx⟩
    obtain ⟨y,xy⟩ := total per.1 (typed old mx).2
    exact ⟨y,(codes _ _ _ _ mn xy).mp mx,(codes _ _ _ _ rs xy).mp rx⟩
  rintro ⟨y,ny,sy⟩
  obtain ⟨x,xy⟩ := per.2.2 y (typed new' ny).2
  exact ⟨x,(codes _ _ _ _ mn xy).mpr ny,(codes _ _ _ _ rs xy).mpr sy⟩

theorem RowRespects.members (old₀ : maps p₀ w w) (old₁ : maps p₁ w w)
    (new₀ : maps p₀' w w) (new₁ : maps p₁' w w)
    (pa : SlotPermutation w α) (pb : SlotPermutation w β)
    (left : CrossClassCodes p₀ p₀' σ α) (right : CrossClassCodes p₁ p₁' τ β)
    (shared : RowRespects α β (SharedIndex q₀ q₁) (SharedIndex q₀' q₁')) :
    RowRespects σ τ (MemberPair p₀ p₁ q₀ q₁) (MemberPair p₀' p₁' q₀' q₁') := by
  intro m n r s mn rs
  constructor
  · rintro ⟨x,t,mx,rt,xt⟩
    obtain ⟨y,xy⟩ := total pa.1 (typed old₀ mx).2
    obtain ⟨u,tu⟩ := total pb.1 (typed old₁ rt).2
    exact ⟨y,u,(left _ _ _ _ mn xy).mp mx,(right _ _ _ _ rs tu).mp rt,
      (shared _ _ _ _ xy tu).mp xt⟩
  rintro ⟨y,u,ny,su,yu⟩
  obtain ⟨x,xy⟩ := pa.2.2 y (typed new₀ ny).2
  obtain ⟨t,tu⟩ := pb.2.2 u (typed new₁ su).2
  exact ⟨x,t,(left _ _ _ _ mn xy).mpr ny,(right _ _ _ _ rs tu).mpr su,
    (shared _ _ _ _ xy tu).mpr yu⟩

private theorem classLimit (H : ZF V) (hw : omega w) (bw : b ∈ w)
    (old : maps p₀ w w) (new' : maps p₀' w w) :
    ∃ d, d ∈ w ∧ sub b d ∧ (∀ x m, x ∈ b → val p₀ x m → m ∈ d) ∧
      (∀ y n, y ∈ b → val p₀' y n → n ∈ d) := by
  obtain ⟨l,lw,lo⟩ := forwardBound H hw old bw
  obtain ⟨r,rw,hi⟩ := forwardBound H hw new' bw
  obtain ⟨t,tw,lt,rt⟩ := jointLength H hw lw rw
  obtain ⟨d,dw,bd,td⟩ := jointLength H hw bw tw
  exact ⟨d,dw,bd,fun x m xb xm => td _ (lt _ (lo x m xb xm)),
    fun y n yb yn => td _ (rt _ (hi y n yb yn))⟩

/-- A single permutation of the common numbering is used by both
wings. The permutations on private slots are fitted independently. -/
theorem TreeAction.crossShared (H : ZF V) (trees : AddressTrees w a L W) (ad : AD w)
    (act : TreeAction w a L W U) (ka : k ∈ a)
    (left : SharedLabels w a L W k c₀ priv₀) (right : SharedLabels w a L W k c₁ priv₁)
    (left' : SharedLabels w a L W k c₀' priv₀) (right' : SharedLabels w a L W k c₁' priv₁)
    (bw : b ∈ w) :
    ∃ σ τ, CrossRow w a L W U k b σ ∧ CrossRow w a L W U k b τ ∧
      RowRespects σ τ (SharedIndex c₀ c₁) (SharedIndex c₀' c₁') ∧
      RowRespects σ σ (SharedIndex c₀ c₀) (SharedIndex c₀' c₀') ∧
      RowRespects τ τ (SharedIndex c₁ c₁) (SharedIndex c₁' c₁') ∧
      ∃ ρ, CrossRow w a L W U k b ρ ∧ CrossSharedCodes c₀ c₀' σ ρ ∧ CrossSharedCodes c₁ c₁' τ ρ := by
  have hw := trees.nats
  obtain ⟨l,lw,lo⟩ := reverseBound H hw left.labels left.single bw
  obtain ⟨r,rw,ro⟩ := reverseBound H hw right.labels right.single bw
  obtain ⟨l',lw',lo'⟩ := reverseBound H hw left'.labels left'.single bw
  obtain ⟨r',rw',ro'⟩ := reverseBound H hw right'.labels right'.single bw
  obtain ⟨u,uw,lu,lu'⟩ := jointLength H hw lw lw'
  obtain ⟨v,vw,rv,rv'⟩ := jointLength H hw rw rw'
  obtain ⟨t,tw,ut,vt⟩ := jointLength H hw uw vw
  obtain ⟨d,dw,bd,td⟩ := jointLength H hw bw tw
  obtain ⟨ρ,pr⟩ := act.crossBase H trees ad ka dw
  obtain ⟨σ,ps,ls⟩ := left.crossLift H trees act ka left' bw pr
    (fun m x mx xb => td _ (ut _ (lu _ (lo m x mx xb))))
    (fun n y ny yb => td _ (ut _ (lu' _ (lo' n y ny yb))))
  obtain ⟨τ,pt,rs⟩ := right.crossLift H trees act ka right' bw pr
    (fun m x mx xb => td _ (vt _ (rv _ (ro m x mx xb))))
    (fun n y ny yb => td _ (vt _ (rv' _ (ro' n y ny yb))))
  exact ⟨σ,τ,ps,pt,ls.respects left.labels left'.labels pr.per rs,
    ls.respects left.labels left'.labels pr.per ls,rs.respects right.labels right'.labels pr.per rs,
    ρ,pr.shorten bd,ls,rs⟩

/-- First move the shared class numbering and the two sets of classes.
Then move the members inside those prescribed classes. -/
theorem TreeAction.crossMembers (H : ZF V) (trees : AddressTrees w a L W) (ad : AD w)
    (act : TreeAction w a L W U) (ia : i ∈ a)
    (left : PairSide w a L W k i j c₀ p₀ q₀ e₀ priv₀ local₀)
    (right : PairSide w a L W k i j c₁ p₁ q₁ e₁ priv₁ local₁)
    (left' : PairSide w a L W k i j c₀' p₀' q₀' e₀' priv₀ local₀)
    (right' : PairSide w a L W k i j c₁' p₁' q₁' e₁' priv₁ local₁)
    (bw : b ∈ w) :
    ∃ σ τ, CrossRow w a L W U i b σ ∧ CrossRow w a L W U i b τ ∧
      RowRespects σ σ (InGroup p₀) (InGroup p₀') ∧ RowRespects τ τ (InGroup p₁) (InGroup p₁') ∧
      RowRespects σ τ (MemberPair p₀ p₁ q₀ q₁) (MemberPair p₀' p₁' q₀' q₁') ∧
      RowRespects σ σ (MemberPair p₀ p₀ q₀ q₀) (MemberPair p₀' p₀' q₀' q₀') ∧
      RowRespects τ τ (MemberPair p₁ p₁ q₁ q₁) (MemberPair p₁' p₁' q₁' q₁') ∧
      ∃ α β ρ, CrossRow w a L W U i b α ∧ CrossRow w a L W U i b β ∧ CrossRow w a L W U i b ρ ∧
        CrossClassCodes p₀ p₀' σ α ∧ CrossClassCodes p₁ p₁' τ β ∧
        CrossSharedCodes q₀ q₀' α ρ ∧ CrossSharedCodes q₁ q₁' β ρ := by
  have hw := trees.nats
  have l := left.classes.labels
  have r := right.classes.labels
  have l' := left'.classes.labels
  have r' := right'.classes.labels
  obtain ⟨u,uw,bu,lo,lo'⟩ := classLimit H hw bw l l'
  obtain ⟨v,vw,_,ro,ro'⟩ := classLimit H hw bw r r'
  obtain ⟨d,dw,ud,vd⟩ := jointLength H hw uw vw
  have bd : sub b d := fun x xb => ud _ (bu x xb)
  obtain ⟨α,β,pa,pb,ab,aa,bb,ρ,pr,ar,br⟩ := act.crossShared H trees ad ia
    left.sharedClasses right.sharedClasses left'.sharedClasses right'.sharedClasses dw
  obtain ⟨σ,ps,ls⟩ := left.classes.crossLift H trees act ia left'.classes bw (pa.shorten ud) lo lo'
  obtain ⟨τ,pt,rs⟩ := right.classes.crossLift H trees act ia right'.classes bw (pb.shorten vd) ro ro'
  exact ⟨σ,τ,ps,pt,ls.respects l l' pa.per,rs.respects r r' pb.per,
    ab.members l r l' r' pa.per pb.per ls rs,aa.members l l l' l' pa.per pa.per ls ls,
    bb.members r r r' r' pb.per pb.per rs rs,
    α,β,ρ,pa.shorten bd,pb.shorten bd,pr.shorten bd,ls,rs,ar,br⟩

theorem TreeAction.crossExtra (H : ZF V) (trees : AddressTrees w a L W) (ad : AD w)
    (act : TreeAction w a L W U) (ja : j ∈ a)
    (old : ClassLabels w a L W j e₀ many) (new' : ClassLabels w a L W j e₀' many)
    (bw : b ∈ w) :
    ∃ σ, CrossRow w a L W U j b σ ∧ RowRespects σ σ (InGroup e₀) (InGroup e₀') ∧
      ∃ ρ, CrossRow w a L W U j b ρ ∧ CrossClassCodes e₀ e₀' σ ρ := by
  obtain ⟨d,dw,bd,lo,hi⟩ := classLimit H trees.nats bw old.labels new'.labels
  obtain ⟨ρ,pr⟩ := act.crossBase H trees ad ja dw
  obtain ⟨σ,ps,cs⟩ := old.crossLift H trees act ja new' bw pr lo hi
  exact ⟨σ,ps,cs.respects old.labels new'.labels pr.per,ρ,pr.shorten bd,cs⟩

#print axioms CrossSharedCodes.respects
#print axioms CrossClassCodes.respects
#print axioms RowRespects.members
#print axioms TreeAction.crossShared
#print axioms TreeAction.crossMembers
#print axioms TreeAction.crossExtra
end IU4102.Native
