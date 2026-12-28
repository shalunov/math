import IU4102LockExchange
import IU4102NativePullLabels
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



theorem MarkBank.traceRevisionAtSplit (H : ZF V) (trees : AddressTrees w a L W)
    (ka : k ∈ a) (ki : succ k i) (ia : i ∈ a)
    (sh : SharedLabels w a L W k c True) (bk : MarkBank w a L W S)
    (old : DiagramMove w a L W U D Y)
    (tr : PartTrials w a L W k i Y (fun m => ¬ Incident c m)) :
    ∃ T, Revision w a L W k S U T ∧
      ∀ Z, DiagramMove w a L W T D Z → TraceDistinct w i c Z := by
  have hw := trees.nats
  obtain ⟨c',sh',inc⟩ := sh.pullByAction H trees ka old.per
  obtain ⟨R,d,act,dw,low,fix,send⟩ := bk.siblingSwitch H trees ki ia sh'
  obtain ⟨T,per,compose'⟩ := act.thenAction H old.per
  have keep : KeepsAssignments S U T := by
    intro j x y jx xy
    obtain ⟨v,xv⟩ := act.defined (old.per.types xy).1 (old.per.types xy).2.1
    cases fix j x v jx xv
    exact (compose' _ _ _).mpr ⟨x,xv,xy⟩
  obtain ⟨U',inv,inverse⟩ := old.per.inverse H
  obtain ⟨h,kh⟩ := total inv.family ka
  have hp := (typed inv.family kh).2
  obtain ⟨b,bw,bd⟩ := reverseBound H hw hp.1 hp.2.1 dw
  refine ⟨T,⟨per,keep,?_⟩,?_⟩
  · intro j jk x y
    constructor
    · intro xy
      have ja := trees.height.1 _ ka _ jk
      obtain ⟨z,xz⟩ := act.defined ja (old.per.types xy).2.1
      cases low _ _ _ jk xz
      exact (compose' j x y).mpr ⟨x,xz,xy⟩
    intro xy
    obtain ⟨z,xz,zy⟩ := (compose' j x y).mp xy
    cases low _ _ _ jk xz
    exact zy
  intro Z new x y xw yw ne
  obtain ⟨m,mx⟩ := per.ontoAt ia xw
  obtain ⟨n,ny⟩ := per.ontoAt ia yw
  obtain ⟨p,mp⟩ := old.per.defined ia (per.types mx).2.1
  obtain ⟨q,nq⟩ := old.per.defined ia (per.types ny).2.1
  have pq : p ≠ q := by
    intro eq
    subst q
    cases old.per.distinct mp nq
    exact ne (per.single mx ny)
  obtain ⟨l,lw,lb,priv,yes,no⟩ := tr.fork H hw (old.per.types mp).2.2 (old.per.types nq).2.2 pq bw
  obtain ⟨v,lv⟩ := total hp.1 lw
  have vl := (inverse _ _ _).mp ⟨h,kh,lv⟩
  obtain ⟨u,vu⟩ := act.defined ka (typed hp.1 lv).2
  obtain ⟨r,ur⟩ := old.per.defined ka (act.types vu).2.2
  have vr := (compose' k v r).mpr ⟨u,vu,ur⟩
  have witness := send v u vu (fun vd => lb (bd _ _ lv vd)) (fun h' => priv ((inc _ _ vl).mp h'))
  exact ⟨r,(per.types vr).2.2,(inc _ _ ur).mp witness,
    (new.link H ki mx vr).mp ((old.link H ki mp vl).mpr yes),
    fun bit => no ((old.link H ki nq vl).mp ((new.link H ki ny vr).mpr bit))⟩


#print axioms MarkBank.traceRevisionAtSplit
end IU4102.Native
