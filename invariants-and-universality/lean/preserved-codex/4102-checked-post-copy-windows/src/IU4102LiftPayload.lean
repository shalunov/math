import IU4102PathDemand
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}
variable {z₀ i₁ i₂ i₃ N : V}
variable {J₀ J₁ J₂ J₃ I₀ I₁ I₂ S₀ S₁ S₂ D₂ D₃ Y₀ Y₁ Y₂ Y₃ x₀ x₁ x₂ x₃
  y₀ y₁ y₂ y₃ w₀ w₁ w₂ z₁ z₂ z₃ X₀ X₁ X₂ G₀ G₁ G₂ H₂ G₃ a₀ a₁ a₂ f₀ f₁ f₂ f₃
  c₂ c₃ c₄ c₅ p₂ p₃ p₄ p₅ q₂ q₃ q₄ q₅ e₂ e₃ e₄ e₅ g₀ g₁ g₂ u₀ u₁ u₂ t₀ t₁ t₂
  h₀ h₁ h₂ j₀ j₁ j₂ l₀ l₁ l₂ k₀ k₁ k₂ m₂ n₂ b₂ d₀ d₁ d₂ r₂ : V}
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}
variable {u₃ s s₀ s₁ s₂ i₀ j₃ a₃ b₃ d₃ V₂ V₃ V₄ G₄ H₃ Z₀ Z₁ Z₂ Z₃ N₀ N₁ N₂ N₃ R₀ R₁ R₂ M₀ M₁ M₂ : V}



def LiftsPayload (w a L W U k d h b f : V) : Prop :=
  ∀ U' x y, TreeAction w a L W U' → BankBelow U U' k →
    MovedCell w L W U' k x y → PayloadRequest k b f x → PayloadRequest k d h y

/-- Pull the whole requested word back before choosing a sibling.
For a limit this uses the actual inverse on every ladder rung. -/
theorem TreeAction.liftPayload (H : ZF V) (trees : AddressTrees w a L W)
    (act : TreeAction w a L W U) (ka : k ∈ a) (dw : d ∈ w) (gh : maps h w w) :
    ∃ b f, b ∈ w ∧ maps f w w ∧ LiftsPayload w a L W U k d h b f := by
  by_cases zk : void k
  · refine ⟨d,h,dw,gh,?_⟩
    intro U' x y _ _ mv request
    rcases mv with ⟨_,rfl⟩|⟨j,jk,_⟩|⟨lk,_⟩
    · exact request
    · exact (zk j (succMem jk)).elim
    exact (lk.1 zk).elim
  by_cases sk : ∃ j, succ j k
  · obtain ⟨j,jk⟩ := sk
    obtain ⟨b,f,bw,gf,pull⟩ := act.pullBits H trees.nats j dw gh
    refine ⟨b,f,bw,gf,?_⟩
    intro U' x y per before mv request
    obtain ⟨j',jk',mask⟩ := (mv.resolve_left (fun h' => zk h'.1)).resolve_right
      (fun h' => h'.1.2 ⟨j,jk⟩)
    cases predEq H jk jk'
    refine ⟨fun lk => (lk.2 ⟨j,jk⟩).elim,?_⟩
    intro n t nd nt
    obtain ⟨m,mn⟩ := act.ontoAt (trees.height.1 k ka j (succMem jk))
      ((omegaOrd H trees.nats).1 d dw n nd)
    obtain ⟨mb,mt⟩ := pull _ _ _ mn nd nt
    have eq := per.maskRead mask ((before j (succMem jk) m n).mp mn)
    exact (succBit jk y n).trans (eq.symm.trans ((succBit jk x m).symm.trans (request.2 _ _ mb mt)))
  have lk : lim k := ⟨zk,sk⟩
  obtain ⟨f,gf,back⟩ := act.prePath H trees ka lk gh
  refine ⟨d,f,dw,gf,?_⟩
  intro U' x y _ before mv request
  have path := ((mv.resolve_left (fun h' => zk h'.1)).resolve_left (fun ⟨j,jk,_⟩ => sk ⟨j,jk⟩)).2
  exact samePathRequest gh lk ((back _ before).isometry H path
    (ordMember (omegaOrd H trees.nats) dw) (request.1 lk))

theorem PayloadRequest.trim (req : PayloadRequest k b f x)
    (db : sub d b) (old : SameWord h f d) : PayloadRequest k d h x :=
  ⟨fun lk => old.trans ((req.1 lk).cut db),
    fun n t nd nt => req.2 n t (db _ nd) ((old _ _ nd).mp nt)⟩

end IU4102.Native
