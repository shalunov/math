import IU4102FreeWing
import IU4102LockEdges
import IU4102SimpleRealization
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o e N X p k i j l c c₃ p₂ q₂ e₂ f r t D Z U A A' D' m n d : V}
variable {priv₀ local₀ : Prop}

/-- On a shared representative the extra constraint is a class
constraint for the second successor rank. -/
theorem ExtraBits.onRepresentatives (rp : Representatives w a L W i p₂ r)
    (desc : ∀ u m, val f u m ↔ ∃ b, val q₂ u b ∧ val r b m)
    (top : ExtraBits A j p₂ q₂ e₂) : ClassBits A j f e₂ := by
  rintro m n l group' ⟨u,ul,_⟩
  obtain ⟨b,ub,bl⟩ := (desc _ _).mp ul
  exact top m n l group' ⟨b,b,rp.2 _ _ bl,rp.2 _ _ bl,u,ub,ub⟩

/-- A bit is controlled by its own physical position or the position
on the representative of its class. -/
theorem ClassBits.projectAgreement (cl : ClassLabels w a L W i p priv₀)
    (rp : Representatives w a L W i p r)
    (old : ClassBits A i c p) (new' : ClassBits A' i c p)
    (left : ∀ m n, (¬ Incident c n ∨ Incident r m) → (LinkBit D i m n ↔ LinkBit A i m n))
    (right : ∀ m n, (¬ Incident c n ∨ Incident r m) → (LinkBit D' i m n ↔ LinkBit A' i m n))
    (mw : m ∈ w) (n : V)
    (same : ∀ l, l = m ∨ (∃ b, val p m b ∧ val r b l) →
      (LinkBit D i l n ↔ LinkBit D' i l n)) :
    LinkBit A i m n ↔ LinkBit A' i m n := by
  by_cases inc : Incident c n
  · obtain ⟨u,un⟩ := inc
    obtain ⟨b,mb⟩ := total cl.labels mw
    obtain ⟨l,bl⟩ := total rp.1.1 (typed cl.labels mb).2
    have group' : InGroup p m l := ⟨b,mb,rp.2 _ _ bl⟩
    have sh : SharedIndex c c n n := ⟨u,un,un⟩
    have read := (left l n (.inr ⟨b,bl⟩)).symm.trans
      ((same l (.inr ⟨b,mb,bl⟩)).trans (right l n (.inr ⟨b,bl⟩)))
    exact (old _ _ _ group' sh).trans (read.trans (new' _ _ _ group' sh).symm)
  exact (left m n (.inl inc)).symm.trans ((same m (.inl rfl)).trans (right m n (.inl inc)))

theorem RawAddressData.sameByLinks (H : ZF V)
    (ra : RawAddressData w a A) (rb : RawAddressData w a A')
    (same : ∀ m n, m ∈ w → (LinkBit A i m n ↔ LinkBit A' i m n)) :
    SameSplit i A A' := by
  by_cases ia : i ∈ a
  · apply rawByCells H ra rb ia
    intro m x mw mx
    obtain ⟨y,my⟩ := rb.cellAt ia mw
    have eq : x = y := by
      apply ext H
      intro n
      constructor
      · intro nx
        obtain ⟨v,mv,nv⟩ := (same m n mw).mp ⟨x,mx,nx⟩
        exact rb.cellUnique mv my ▸ nv
      intro ny
      obtain ⟨v,mv,nv⟩ := (same m n mw).mpr ⟨y,my,ny⟩
      exact ra.cellUnique mv mx ▸ nv
    exact eq.symm ▸ my
  exact fun _ => iff_of_false (fun h => ia (typed ra.family h).1) (fun h => ia (typed rb.family h).1)

/-- Equality of both complete rows, independent of the other payloads. -/
theorem FreeWing.unique (H : ZF V)
    (side : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (rp : Representatives w a L W i p₂ r) (tp : Representatives w a L W j e₂ t)
    (desc : ∀ u m, val f u m ↔ ∃ b, val q₂ u b ∧ val r b m)
    (ra : RawAddressData w a A) (rb : RawAddressData w a A')
    (old : ClassBits A i c₃ p₂) (top : ExtraBits A j p₂ q₂ e₂)
    (new' : ClassBits A' i c₃ p₂) (top' : ExtraBits A' j p₂ q₂ e₂)
    (one : FreeWing i j c₃ r f t D A) (two : FreeWing i j c₃ r f t D A') :
    SameSplit i A A' ∧ SameSplit j A A' := by
  exact ⟨ra.sameByLinks H rb (fun _ n mw => old.projectAgreement side.classes rp new'
      one.1 two.1 mw n (fun _ _ => Iff.rfl)),
    ra.sameByLinks H rb (fun _ n mw => (top.onRepresentatives rp desc).projectAgreement
      side.extra tp (top'.onRepresentatives rp desc) one.2 two.2 mw n (fun _ _ => Iff.rfl))⟩

/-- Every finite collection of output positions is controlled by a
fixed finite set of input positions, uniform over all diagrams. -/
theorem Representatives.control (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (cl : ClassLabels w a L W i p priv₀) (rp : Representatives w a L W i p r) (dw : d ∈ w) :
    ∃ b, b ∈ w ∧ ∀ q m n l s, q ∈ d → CellPosition w I z o N q i m n →
      (l = m ∨ (∃ u, val p m u ∧ val r u l)) → CellPosition w I z o N s i l n → s ∈ b := by
  obtain ⟨a',aw,bound⟩ := slotBound H hw num bank dw
  obtain ⟨h,hw',first⟩ := forwardBound H hw cl.labels aw
  obtain ⟨y,yw,second⟩ := forwardBound H hw rp.1.1 hw'
  obtain ⟨g,gw,ag,yg⟩ := jointLength H hw aw yw
  obtain ⟨s,sw,get⟩ := bank.coordBound H hw num i aw gw
  refine ⟨s,sw,?_⟩
  intro q m n l v qd pos lookup at'
  obtain ⟨ma,na⟩ := bound _ _ _ _ qd pos
  apply get l n v _ na at'
  rcases lookup with rfl|⟨u,mu,ul⟩
  · exact ag _ ma
  exact yg _ (second _ _ (first _ _ ma mu) ul)

theorem RawAddressData.digitOfLink (ki : succ k i)
    (ra : RawAddressData w a A) (rb : RawAddressData w a A')
    {x y : V} (mx : rel A i m x) (my : rel A' i m y)
    (same : LinkBit A i m n ↔ LinkBit A' i m n) : DigitAt i n x y := by
  refine ⟨(succBit ki x n).trans (Iff.trans ?_ (succBit ki y n).symm),
    fun li => (li.2 ⟨k,ki⟩).elim⟩
  constructor
  · intro nx
    obtain ⟨v,mv,nv⟩ := same.mp ⟨x,mx,nx⟩
    exact rb.cellUnique mv my ▸ nv
  intro ny
  obtain ⟨v,mv,nv⟩ := same.mpr ⟨y,my,ny⟩
  exact ra.cellUnique mv mx ▸ nv

theorem Representatives.nearRow (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (ki : succ k i) (cl : ClassLabels w a L W i p priv₀)
    (rp : Representatives w a L W i p r) (dw : d ∈ w) :
    ∃ b, b ∈ w ∧ ∀ c D D' A A', RawAddressData w a D → RawAddressData w a D' →
      RawAddressData w a A → RawAddressData w a A' →
      ClassBits A i c p → ClassBits A' i c p →
      (∀ m n, (¬ Incident c n ∨ Incident r m) → (LinkBit D i m n ↔ LinkBit A i m n)) →
      (∀ m n, (¬ Incident c n ∨ Incident r m) → (LinkBit D' i m n ↔ LinkBit A' i m n)) →
      Near w I z o N b D D' →
      ∀ q m n x y, q ∈ d → CellPosition w I z o N q i m n → rel A i m x → rel A' i m y →
        DigitAt i n x y := by
  obtain ⟨b,bw,bound⟩ := rp.control H hw num bank cl dw
  refine ⟨b,bw,?_⟩
  intro c D D' A A' rd rd' ra ra' old new' left right near q m n x y qd pos mx my
  obtain ⟨_,ia,mw,nw⟩ := pos.extent bank
  apply ra.digitOfLink ki ra' mx my
  apply old.projectAgreement cl rp new' left right mw n
  intro l lookup
  have lw : l ∈ w := by
    rcases lookup with rfl|⟨_,_,ul⟩
    · exact mw
    exact (typed rp.1.1 ul).2
  obtain ⟨s,at'⟩ := bank.position H hw num ia lw nw
  exact near.keepsLink rd rd' bank ki (bound q m n l s qd pos lookup at') at'

theorem PairSide.controlFreeWing (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (ki : succ k i) (ij : succ i j)
    (side : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (rp : Representatives w a L W i p₂ r) (tp : Representatives w a L W j e₂ t)
    (desc : ∀ u m, val f u m ↔ ∃ b, val q₂ u b ∧ val r b m) (dw : d ∈ w) :
    ∃ b, b ∈ w ∧ ∀ D D' A A', RawAddressData w a D → RawAddressData w a D' →
      RawAddressData w a A → RawAddressData w a A' →
      ClassBits A i c₃ p₂ → ExtraBits A j p₂ q₂ e₂ →
      ClassBits A' i c₃ p₂ → ExtraBits A' j p₂ q₂ e₂ →
      FreeWing i j c₃ r f t D A → FreeWing i j c₃ r f t D' A' → Near w I z o N b D D' →
      ∀ q l m n x y, q ∈ d → CellPosition w I z o N q l m n → l = i ∨ l = j →
        rel A l m x → rel A' l m y → DigitAt l n x y := by
  obtain ⟨b₀,w₀,one⟩ := rp.nearRow H hw num bank ki side.classes dw
  obtain ⟨b₁,w₁,two⟩ := tp.nearRow H hw num bank ij side.extra dw
  obtain ⟨b,bw,l₀,l₁⟩ := jointLength H hw w₀ w₁
  refine ⟨b,bw,?_⟩
  intro D D' A A' rd rd' ra ra' old top new' top' free free' near q l m n x y qd pos ranks mx my
  rcases ranks with rfl|rfl
  · exact one _ _ _ _ _ rd rd' ra ra' old new' free.1 free'.1
      (fun _ _ _ _ _ _ h => near _ _ _ _ _ _ (l₀ _ h)) q m n x y qd pos mx my
  exact two _ _ _ _ _ rd rd' ra ra' (top.onRepresentatives rp desc) (top'.onRepresentatives rp desc)
    free.2 free'.2 (fun _ _ _ _ _ _ h => near _ _ _ _ _ _ (l₁ _ h)) q m n x y qd pos mx my

#print axioms FreeWing.unique
#print axioms Representatives.control
#print axioms PairSide.controlFreeWing
end IU4102.Native
