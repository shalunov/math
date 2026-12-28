import IU4102MatchOpen
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o N z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁ D D₀ D₁ X p e : V}
variable {priv₀ priv₁ local₀ local₁ : Prop}

/-- The cutoff is chosen before the target and its requested precision.
The two actions need only retain the assignments in the old banks. -/
def FiniteFit (w a L W I z o N z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁ D₀ D₁ : V) : Prop :=
  ∀ S₀ S₁ U₀ U₁ Y₀ Y₁ s d,
    PairWindow w a L W I z o N k V₀ V₁ D₀ D₁ S₀ S₁ U₀ U₁ Y₀ Y₁ s d →
    JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁ →
    MarkBank w a L W S₀ → MarkBank w a L W S₁ →
    ∃ l, l ∈ w ∧ ∀ r Y Z, SameWord s r l → val V₀ r Y → val V₁ r Z →
      (∀ m x, m ∈ l → (rel Y z₀ m x ↔ rel Y₀ z₀ m x)) →
      (∀ m x, m ∈ l → (rel Z z₀ m x ↔ rel Y₁ z₀ m x)) →
      ∀ c, c ∈ w → ∃ U₂ U₃ Y₂ Y₃,
        JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₂ U₃ ∧
        KeepsAssignments S₀ U₀ U₂ ∧ KeepsAssignments S₁ U₁ U₃ ∧
        DiagramMove w a L W U₂ D₀ Y₂ ∧ DiagramMove w a L W U₃ D₁ Y₃ ∧
        Near w I z o N c Y Y₂ ∧ Near w I z o N c Z Y₃

/-- Each individual test can be met while retaining a word prefix and
the complete bottom payloads at any bounded set of initial slots. -/
def WindowPins (w a L W I z o N z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁ D D₀ D₁ : V) : Prop :=
  ∀ S₀ S₁ U₀ U₁ Y₀ Y₁ s d,
    PairWindow w a L W I z o N k V₀ V₁ D₀ D₁ S₀ S₁ U₀ U₁ Y₀ Y₁ s d →
    JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁ →
    MarkBank w a L W S₀ → MarkBank w a L W S₁ →
    ∀ l b n, l ∈ w → b ∈ w → n ∈ w → ∃ r Y Z,
      maps r w w ∧ SameWord s r l ∧ row D n r ∧ val V₀ r Y ∧ val V₁ r Z ∧
      (∀ m x, m ∈ b → (rel Y z₀ m x ↔ rel Y₀ z₀ m x)) ∧
      (∀ m x, m ∈ b → (rel Z z₀ m x ↔ rel Y₁ z₀ m x))

theorem FiniteFit.service (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (left : PairSide w a L W k i j c₀ p₀ q₀ e₀ priv₀ local₀)
    (right : PairSide w a L W k i j c₁ p₁ q₁ e₁ priv₁ local₁)
    (seed : TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ D₀ D₁)
    (full : OpenTypedChart w a I z o N X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁)
    (tests : RealTests w D)
    (fit : FiniteFit w a L W I z o N z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁ D₀ D₁)
    (pins : WindowPins w a L W I z o N z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁ D D₀ D₁) :
    JointService w a L W I z o N k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁ D D₀ D₁ := by
  intro S₀ S₁ U₀ U₁ Y₀ Y₁ s d win joint m₀ m₁ n nw
  obtain ⟨l,lw,match'⟩ := fit _ _ _ _ _ _ _ _ win joint m₀ m₁
  obtain ⟨b,bw,db,lb⟩ := jointLength H trees.nats win.length lw
  obtain ⟨r,Y,Z,_,sr,⟨A,na,ra⟩,ry,rz,pin₀,pin₁⟩ :=
    pins _ _ _ _ _ _ _ _ win joint m₀ m₁ b l n bw lw nw
  obtain ⟨h,hw,stay⟩ := (typed tests na).2.2.1 r ra
  obtain ⟨c,cw,dc,hc⟩ := jointLength H trees.nats win.length hw
  obtain ⟨U₂,U₃,Y₂,Y₃,banks,keep₀,keep₁,mv₀,mv₁,ny,nz⟩ :=
    match' r Y Z (sr.cut lb) ry rz pin₀ pin₁ c cw
  have pair' := banks.transport H trees ka ki ij left right mv₀ mv₁ seed
  obtain ⟨q,gq,rq,qy,qz⟩ := full.reopen _ _ _ _ _ _ ry rz
    ((chart.space _).mpr mv₀.target) ((chart.space _).mpr mv₁.target) pair' cw ny nz
  obtain ⟨T₀,t₀,inc₀,rec₀⟩ := m₀.recordWindow H trees num bank mv₀ cw
  obtain ⟨T₁,t₁,inc₁,rec₁⟩ := m₁.recordWindow H trees num bank mv₁ cw
  exact ⟨T₀,T₁,U₂,U₃,Y₂,Y₃,q,c,⟨t₀,banks.left,inc₀,keep₀⟩,
    ⟨t₁,banks.right,inc₁,keep₁⟩,banks,
    ⟨qy,qz,mv₀,mv₁,banks.prefixBank,t₀.1,t₁.1,cw,rec₀,rec₁⟩,
    gq,(sr.cut db).trans (rq.cut dc),cw,
    fun v gv qv => ⟨A,na,stay v gv ((rq.trans qv).cut hc)⟩⟩

#print axioms FiniteFit.service
end IU4102.Native
