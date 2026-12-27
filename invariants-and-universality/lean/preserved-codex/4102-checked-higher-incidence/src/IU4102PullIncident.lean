import IU4102FreshClass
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



def ToEndpoint (c₀ c₁ h r v : V) : Prop :=
  ∃ l, SharedIndex c₀ c₁ r l ∧ val h l v

def toEndpointF (c₀ c₁ h r v : Nat) : F :=
  ex (both (sharedIndexF (c₀+1) (c₁+1) (r+1) 0) (valF (h+1) 0 (v+1)))

theorem toEndpointS (s : Nat → V) (c₀ c₁ h r v : Nat) :
    sat (toEndpointF c₀ c₁ h r v) s ↔
      ToEndpoint (s c₀) (s c₁) (s h) (s r) (s v) := by
  simp only [toEndpointF,ToEndpoint,exS,andS,sharedIndexS,valS,push]

def PullIncident (c₀ c₁ h z r v : V) : Prop :=
  ToEndpoint c₀ c₁ h r v ∨ ((¬ ∃ t, ToEndpoint c₀ c₁ h r t) ∧ v = z)

def pullIncidentF (c₀ c₁ h z r v : Nat) : F :=
  alt (toEndpointF c₀ c₁ h r v)
    (both (.imp (ex (toEndpointF (c₀+1) (c₁+1) (h+1) (r+1) 0)) .bot) (.eq v z))

theorem pullIncidentS (s : Nat → V) (c₀ c₁ h z r v : Nat) :
    sat (pullIncidentF c₀ c₁ h z r v) s ↔
      PullIncident (s c₀) (s c₁) (s h) (s z) (s r) (s v) := by
  simp only [pullIncidentF,PullIncident,orS,andS,Not,sat,exS,toEndpointS,push]

theorem SharedLabels.pullDemand (H : ZF V) (hw : omega w)
    (left : SharedLabels w a L W k c₀ priv₀) (mid : SharedLabels w a L W k c₁ priv₁)
    (dw : d ∈ w) (gh : maps h d w) :
    ∃ e t, e ∈ w ∧ maps t e w ∧
      ∀ l v, l ∈ d → val h l v → Incident c₁ l → ∃ r, r ∈ e ∧ SharedIndex c₀ c₁ r l ∧ val t r v := by
  obtain ⟨b,bw,back⟩ := reverseBound H hw mid.labels mid.single dw
  obtain ⟨e,ew,front⟩ := forwardBound H hw left.labels bw
  obtain ⟨z',zw,_⟩ := hw.1.1
  obtain ⟨t,gt,read⟩ := codedGraph (A := el e) (T := el w) H ⟨e,fun _ => Iff.rfl⟩
    (PullIncident c₀ c₁ h z') (pullIncidentF 2 3 4 5 1 0)
    (push c₀ (push c₁ (push h fun _ => z'))) (by intros; simp only [pullIncidentS,push]) (by
      intro r _
      by_cases ok : ∃ v, ToEndpoint c₀ c₁ h r v
      · obtain ⟨v,l,⟨m,mr,ml⟩,lv⟩ := ok
        refine ⟨v,(typed gh lv).2,fun u => ⟨?_,fun eq => .inl ⟨l,⟨m,mr,ml⟩,eq.symm ▸ lv⟩⟩⟩
        rintro (⟨l',⟨n,nr,nl⟩,lu⟩|no)
        · cases left.single m n r mr nr
          cases unique mid.labels ml nl
          exact unique gh lu lv
        exact (no.1 ⟨v,l,⟨m,mr,ml⟩,lv⟩).elim
      exact ⟨z',zw,fun u => ⟨fun h' => (h'.resolve_left fun hu => ok ⟨u,hu⟩).2,
        fun eq => .inr ⟨ok,eq⟩⟩⟩)
  refine ⟨e,t,ew,gt,?_⟩
  rintro l v ld lv ⟨m,ml⟩
  obtain ⟨r,mr⟩ := total left.labels (typed mid.labels ml).1
  have re := front m r (back m l ml ld) mr
  exact ⟨r,re,⟨m,mr,ml⟩,(read r v).mpr ⟨re,.inl ⟨l,⟨m,mr,ml⟩,lv⟩⟩⟩

theorem GridTrials.swap (grid : GridTrials w a L W i j p₀ p₁ D) :
    GridTrials w a L W i j p₁ p₀ D := by
  intro s t b d h g sw tw sib bw dw gh gg
  obtain ⟨m,mw,mb,mt,ms,down,up⟩ := grid t s b d h g tw sw sib.symm bw dw gh gg
  exact ⟨m,mw,mb,ms,mt,down,up⟩

theorem GridTrials.after (grid : GridTrials w a L W i j p₀ p₁ D)
    (tail' : RawAfter a D T k) (ia : i ∈ a) (ik : i ∉ k) (jk : j ∉ k) :
    GridTrials w a L W i j p₀ p₁ T := by
  intro s t b d h g sw tw sib bw dw gh gg
  obtain ⟨m,mw,mb,ms,mt,down,up⟩ := grid s t b d h g sw tw sib bw dw gh gg
  have bit (r n l : V) (ra : r ∈ a) (rk : r ∉ k) : LinkBit T r n l ↔ LinkBit D r n l :=
    ⟨fun ⟨v,rn,lv⟩ => ⟨v,(tail'.cell ra rk).mpr rn,lv⟩,
     fun ⟨v,rn,lv⟩ => ⟨v,(tail'.cell ra rk).mp rn,lv⟩⟩
  exact ⟨m,mw,mb,ms,mt,fun n v nd nv => (bit i m n ia ik).trans (down n v nd nv),
    fun ja n v nd nv => (bit j n m ja jk).trans (up ja n v nd nv)⟩

end IU4102.Native
