import IU4102MatchRestore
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


def ServiceStep (w a L W I z o N k p₄ p₅ D D₀ D₁ S₀ S₁ U₀ U₁ s d n j₀ j₁ x₀ x₁ y₀ y₁ : V) : Prop :=
  ∃ T₀ T₁ U₂ U₃ Y₂ Y₃ q c,
    Grows w a L W S₀ U₀ T₀ U₂ ∧ Grows w a L W S₁ U₁ T₁ U₃ ∧
    BothWays T₀ U₂ j₀ x₀ y₀ ∧ BothWays T₁ U₃ j₁ x₁ y₁ ∧
    PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ T₀ T₁ U₂ U₃ Y₂ Y₃ q c ∧
    maps q w w ∧ SameWord s q d ∧ sub d c ∧ Served w D n q c ∧
    ∀ A j b, sub b d → Served w A j s b → Served w A j q c

/- No "cites" assumption on the incoming word. Canonicalize its hidden digits
    temporarily, then install the literal original prefix on the serviced actions. -/
set_option maxHeartbeats 1400000 in
theorem FiniteSelection.service (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (zk : void k) (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (height : FirstThree a k i j)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (left : PostCopy w a L W k i j l p₂ e₂ D₀) (right' : PostCopy w a L W k i j l p₃ e₃ D₁)
    (tests : PatchTests w u v D A)
    (selection : FiniteSelection w a L W I z o N e k u v p₄ p₅ A t f D₀ D₁ r)
    (win : PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ Y₀ Y₁ s d)
    (m₀ : MarkBank w a L W S₀) (m₁ : MarkBank w a L W S₁)
    (nw : n ∈ w) (ja : j₀ ∈ a) (jb : j₁ ∈ a)
    (xw : x₀ ∈ w) (xv : x₁ ∈ w) (yw : y₀ ∈ w) (yv : y₁ ∈ w) :
    ServiceStep w a L W I z o N k p₄ p₅ D D₀ D₁ S₀ S₁ U₀ U₁ s d n j₀ j₁ x₀ x₁ y₀ y₁ := by
  have hw := trees.nats
  have prod := pair'.splice.product
  have gs := (typed pair'.graphs.1 win.code₀).1
  obtain ⟨x,sx⟩ := total prod.fst gs
  obtain ⟨y,sy⟩ := total prod.snd gs
  obtain ⟨l',lw,use'⟩ := tests n d x y nw win.length (typed prod.fst sx).2 (typed prod.snd sy).2
  obtain ⟨q,_,start⟩ := selection.1 _ _ _ _ win.move₀ win.move₁
  obtain ⟨cite,record⟩ := start d win.length
  obtain ⟨B₀,B₁,b₀,b₁,inc₀,inc₁,canon⟩ := record S₀ S₁ m₀ m₁
  obtain ⟨G₀,G₁,g₀,g₁,more₀,more₁,ways₀,ways₁,step⟩ :=
    selection.2 _ _ _ _ _ _ _ _ canon b₀ b₁ cite _ _ _ _ _ _ ja jb xw xv yw yv
  have ref' := step U₀ U₁
    ⟨win.move₀.per,fun _ _ _ _ p => p,fun _ _ _ _ => Iff.rfl⟩
    ⟨win.move₁.per,fun _ _ _ _ p => p,fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨T₀,T₁,U₂,U₃,Y₂,Y₃,q',c,_,gr₀,gr₁,out,_,word,dc,hit,_⟩ :=
    ref'.realize H trees zz tr zk ki ij ia height num bank chart mask pair' left right' g₀ g₁ lw
  obtain ⟨ne₀,ne₁⟩ := pair'.nearPair H hw num bank chart canon.code₀ canon.code₁
    out.code₀ out.code₁ win.length word
  obtain ⟨t',gt,same,patch,ty,tz⟩ := pair'.restore H hw num bank chart mask zk win.length
    sx sy win.code₀ win.code₁ ne₀ ne₁ out.code₀ out.code₁
  have a₀ : Grows w a L W S₀ U₀ G₀ U₀ :=
    ⟨g₀,win.move₀.per,inc₀.chain more₀,fun _ _ _ _ a' => a'⟩
  have a₁ : Grows w a L W S₁ U₁ G₁ U₁ :=
    ⟨g₁,win.move₁.per,inc₁.chain more₁,fun _ _ _ _ a' => a'⟩
  exact ⟨T₀,T₁,U₂,U₃,Y₂,Y₃,t',c,a₀.chain gr₀,a₁.chain gr₁,gr₀.bothWays ways₀,gr₁.bothWays ways₁,
    ⟨ty,tz,out.move₀,out.move₁,out.prefixEq,out.closed₀,out.closed₁,out.length,out.win₀,out.win₁⟩,
    gt,same,dc,patch.serve H prod dc use' hit,fun _ _ _ bd old => old.prolong same bd dc out.length⟩


end IU4102.Native
