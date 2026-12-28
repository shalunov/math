import IU4102JointProjectionSections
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

variable {P' : V}

theorem pastToWord (gx : maps x w w) (gy : maps y w w)
    (kw : sub k w) (ph : past x k h) (hy : sub h y) : SameWord x y k := by
  intro n b nk
  have read : ∀ v, val x n v → val y n v := fun v nv =>
    let ⟨t,th,pair⟩ := (valPast ph).mpr ⟨nk,nv⟩
    ⟨t,hy _ th,pair⟩
  refine ⟨read _,fun nb => ?_⟩
  obtain ⟨v,nv⟩ := total gx (kw _ nk)
  exact (unique gy (read _ nv) nb) ▸ nv

def FibreDense (w p D x : V) : Prop :=
  ∀ s d, val p s x → d ∈ w → ∃ t, val p t x ∧ SameWord s t d ∧ Passes w D t

theorem OpenParam.fibreDense (H : ZF V) (hw : omega w) (ad : AD w)
    (op : OpenParam w p) (tests : RealTests w D) :
    ∃ T, RealTests w T ∧ ∀ x, Passes w T x → FibreDense w p D x := by
  obtain ⟨T,gt,hit⟩ := op.fibreRequests H hw ad tests
  refine ⟨T,gt,?_⟩
  intro x px s d sx dw
  obtain ⟨R,rr⟩ := graphSpace H w w
  obtain ⟨X,read⟩ := sep H R (fun y => val p y x ∧ SameWord s y d)
    (both (valF 1 0 2) (internalSameWordF 3 0 4))
    (push p (push x (push s fun _ => d))) (by intro; simp only [andS,valS,internalSameWordS,push])
  have space : ∀ y, y ∈ X → maps y w w := fun _ h => (rr _).mp ((read _).mp h).1
  have live : ∃ y, y ∈ X :=
    ⟨s,(read _).mpr ⟨(rr _).mpr (typed op.fn sx).1,sx,.refl _ _⟩⟩
  have dense : DenseAt w X D := by
    intro y k i yX kw iw
    obtain ⟨_,yx,sy⟩ := (read y).mp yX
    obtain ⟨l,lw,dl,kl⟩ := jointLength H hw dw kw
    obtain ⟨h,ph⟩ := pastExists H y l
    have gy := space _ yX
    have acc : Accessible w p h x :=
      fun j _ => ⟨y,x,yx,samePrefixSub H ph (.refl _ _),.refl _ _⟩
    obtain ⟨t,tx,ht,A,iA,ta⟩ := hit x px i y l h iw gy lw ph acc
    have gt' := (typed op.fn tx).1
    have yt := pastToWord gy gt' ((omegaOrd H hw).1 _ lw) ph ht
    obtain ⟨b,bw,serve⟩ := (typed tests iA).2.2.1 t ta
    exact ⟨t,b,(read _).mpr ⟨(rr _).mpr gt',tx,sy.trans (yt.cut dl)⟩,yt.cut kl,bw,
      fun _ gu word => ⟨A,iA,serve _ gu word⟩⟩
  obtain ⟨y,gy,py,approx⟩ := dense.branch H hw ad space live
  obtain ⟨q,qX,qy⟩ := approx _ dw
  refine ⟨y,?_,(((read _).mp qX).2.2).trans qy,py⟩
  obtain ⟨z',yz⟩ := total op.fn gy
  have eq : z' = x := by
    apply graphValUnique H (typed op.fn yz).2 (typed op.fn sx).2
    intro n v
    by_cases nw : n ∈ w
    · obtain ⟨b,bw,nb⟩ := hw.1.2 _ nw
      obtain ⟨l,lw,cont⟩ := op.continuous _ _ _ yz bw
      obtain ⟨r,rX,ry⟩ := approx _ lw
      exact cont _ _ ((read _).mp rX).2.1 ry.symm _ _ (succMem nb)
    exact iff_of_false (fun h => nw (typed (typed op.fn yz).2 h).1)
      (fun h => nw (typed (typed op.fn sx).2 h).1)
  exact eq ▸ yz

end IU4102.Native
