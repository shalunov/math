import IU4102PhysicalRosters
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



def ForwardBound (w f b : V) : Prop :=
  ∃ d, d ∈ w ∧ ∀ r m, r ∈ b → val f r m → m ∈ d

def forwardBoundF (w f b : Nat) : F :=
  ex (both (.mem 0 (w+1)) (.all (.all (.imp (.mem 1 (b+3)) (.imp (valF (f+3) 1 0) (.mem 0 2))))))

theorem forwardBoundS (s : Nat → V) (w f b : Nat) :
    sat (forwardBoundF w f b) s ↔
      ForwardBound (s w) (s f) (s b) := by
  simp only [forwardBoundF,ForwardBound,exS,andS,sat,valS,push]

theorem forwardBound (H : ZF V) (hw : omega w) (gf : maps f w w) (bw : b ∈ w) : ForwardBound w f b := by
  refine stepInduction H hw (ForwardBound w f) (forwardBoundF 1 2 0) (push w fun _ => f)
    (by intro; simp only [forwardBoundS,push]) ?_ ?_ b bw
  · exact fun i iw zi => ⟨i,iw,fun r _ ri => (zi r ri).elim⟩
  rintro i j iw _ ij ⟨d,dw,bd⟩
  obtain ⟨m,im⟩ := total gf iw
  obtain ⟨s,sw,ms⟩ := hw.1.2 m (typed gf im).2
  obtain ⟨l,lw,dl,sl⟩ := jointLength H hw dw sw
  refine ⟨l,lw,?_⟩
  intro r n rj rn
  rcases (ij r).mp rj with ri|rfl
  · exact dl n (bd r n ri rn)
  exact unique gf im rn ▸ sl m (succMem ms)

/-- A transversal uses the least member in each class. It is internal
also for infinite classes on a nonsingleton side. -/
theorem ClassLabels.transversal (H : ZF V) (hw : omega w)
    (classes : ClassLabels w a L W i p priv₀) (shared : SharedLabels w a L W i q local₀) :
    ∃ f, FibreInjection w a L W i f ∧ ∀ t m r, val f t m → val q t r → val p m r := by
  obtain ⟨f,gf,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (fun t m => ∃ r, val q t r ∧ firstOn w (fun l => val p l r) m)
    (ex (both (valF 3 2 0) (both (.mem 1 4) (both (valF 5 1 0)
      (.all (.imp (.mem 0 2) (.imp (valF 6 0 1) .bot)))))))
    (push q (push w fun _ => p)) (by intros; simp only [exS,andS,firstOn,valS,sat,Not,push]) (by
      intro t tw
      obtain ⟨r,tr⟩ := total shared.labels tw
      obtain ⟨m,mr⟩ := classes.covers r (typed shared.labels tr).2
      obtain ⟨l,first⟩ := firstExists H (omegaOrd H hw) (fun u => val p u r)
        (valF 1 0 2) (push p fun _ => r) (by intro; simp only [valS,push])
        ⟨m,(typed classes.labels mr).1,mr⟩
      refine ⟨l,first.1,fun n => ⟨?_,fun eq => ⟨r,tr,eq.symm ▸ first⟩⟩⟩
      rintro ⟨s,ts,other⟩
      cases IU4103.unique shared.labels tr ts
      exact firstUnique H (omegaOrd H hw) other first)
  refine ⟨f,⟨gf,?_,?_⟩,?_⟩
  · intro s t m sm tm
    obtain ⟨r,sr,_,mr,_⟩ := ((read s m).mp sm).2
    obtain ⟨u,tu,_,mu,_⟩ := ((read t m).mp tm).2
    cases IU4103.unique classes.labels mr mu
    exact shared.single s t r sr tu
  · intro t m tm
    obtain ⟨r,tr,_,mr,_⟩ := ((read t m).mp tm).2
    exact (shared.parent t r tr).trans (classes.parent m r mr).symm
  intro t m r tm tr
  obtain ⟨u,tu,_,mu,_⟩ := ((read t m).mp tm).2
  cases IU4103.unique shared.labels tr tu
  exact mu

theorem FibreTrials.fresh (H : ZF V) (hw : omega w)
    (fi : FibreInjection w a L W i f) (other : SharedLabels w a L W i q local₀)
    (trials : FibreTrials w a L W i j f D) (sw : s ∈ w)
    (bw : b ∈ w) (dw : d ∈ w) (gh : maps h d w) (gg : maps g d w) :
    ∃ m t r, m ∈ w ∧ m ∉ b ∧ Siblings w a L W i s m ∧ val f t m ∧ val q t r ∧ r ∉ b ∧
      ReadsDown D i m d h ∧ (j ∈ a → ReadsUp D j m d g) := by
  obtain ⟨l,lw,limit⟩ := reverseBound H hw other.labels other.single bw
  obtain ⟨a',aw,bd⟩ := forwardBound H hw fi.1 lw
  obtain ⟨c,cw,bc,ac⟩ := jointLength H hw bw aw
  obtain ⟨m,t,mw,mc,sm,tm,down,up⟩ := trials s c d h g sw cw dw gh gg
  obtain ⟨r,tr⟩ := total other.labels (typed fi.1 tm).1
  exact ⟨m,t,r,mw,fun mb => mc (bc m mb),sm,tm,tr,fun rb =>
    mc (ac m (bd t m (limit t r tr rb) tm)),down,up⟩

end IU4102.Native
