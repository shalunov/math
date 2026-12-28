import IU13BViewsConcert

namespace IU13B1.Views
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}

open IU13B1.Towers IU13B.ModelBT.Wadge.Safety
variable {B₀ V₀ J₀ μ₀ ξ η γ i₁ q₀ z₀ z₁ : M.obj}


def Satisfies (M : ZFCModel.{0}) (F κ i j g : M.obj) :=
  M.Map g F κ ∧ ∀ n, M.mem n M.omega →
    ∃ p, M.Map p (M.app i n) κ ∧ M.sub p g ∧ M.mem p (M.app j n)

def Rich (M : ZFCModel.{0}) (F κ μ B i ν f : M.obj) :=
  ∀ j, M.Map j M.omega (M.power (M.power B)) →
    (∀ n, M.mem n M.omega → M.mem (M.app j n) (M.app ν n)) →
    ∃ X, M.mem X μ ∧ ∀ a g, Rising M a κ X → M.Map g F κ → Change M a f g →
      Satisfies M F κ i j g

theorem abundant (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (l : Normal M κ μ) (w : M.mem M.omega κ)
    (mf : M.Map f F κ) (diag : Diagram M d π ρ F f)
    (a' : Sequence M F d π ρ κ μ B S i ν)
    (m₀ : M.Map d F M.omega) (di : M.InjOn d F) : Rich M F κ μ B i ν f := by
  intro j mj large
  obtain ⟨_,r'⟩ := M.relate M.omega μ (push i (push j (push κ (M.env f))))
    (fun t => ∃ A R h, M.atPair (t 2) (t 0) A ∧ M.atPair (t 3) (t 0) R ∧
      M.Map h A (t 4) ∧ M.sub h (t 5) ∧
      ∀ a v, Rising M a (t 4) (t 1) → M.Map v A (t 4) → Change M a h v → M.mem v R)
    (by unfold Rising Change; sets16410)
  change M.Rel M.omega μ _ (fun n X => ∃ A R h, M.atPair i n A ∧ M.atPair j n R ∧ M.Map h A κ ∧
    M.sub h f ∧ ∀ a v, Rising M a κ X → M.Map v A κ → Change M a h v → M.mem v R) at r'
  obtain ⟨b',m',k'⟩ := select r' (by
    intro n hn
    have ha := a'.1.2 _ hn
    have sub := (M.laws.power_spec _ _).mp ha.1
    obtain ⟨h,m,s'⟩ := Wadge.restrict_map mf sub
    have sh := a'.shows m₀ di o u₀ l w hn m (diag.sub sub mf m s')
    obtain ⟨X,x₀,y₀⟩ := ((sh _).mp (large n hn)).2
    exact ⟨X,x₀,_,_,_,ha.2,(mj.2 _ hn).2,m,s',y₀⟩)
  obtain ⟨X,hx,usage⟩ := u₀.complete _ _ w m'
  refine ⟨X,hx,?_⟩
  intro a g ra mg c'
  refine ⟨mg,?_⟩
  intro n hn
  obtain ⟨_,_,h,y₀,y₁,r₀,c,q'⟩ := k' _ hn
  obtain rfl := map_at a'.1 y₀
  obtain rfl := map_at mj y₁
  obtain ⟨v',m₁,t₀,k₀⟩ := restrict_change mg c' ((M.laws.power_spec _ _).mp (a'.1.2 _ hn).1) r₀ c
  exact ⟨_,m₁,t₀,q' a v' (ra.weaken (usage _ hn)) m₁ k₀⟩

theorem Rich.thread (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (mf : M.Map f F κ)
    (r' : Rich M F κ μ B i ν f) : Threaded M F B κ i ν := by
  intro j mj ev
  obtain ⟨X,a',h'⟩ := r' _ mj ev
  obtain ⟨a,ra⟩ := long o u₀ a'
  obtain ⟨g,mg,c⟩ := compose mf (widen ra.1 (u₀.sets _ a'))
  exact ⟨g,h' _ _ ra mg c⟩

end IU13B1.Views
