import IU13BViewsFan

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


variable {ρ' i' ν' f' j' y' : M.obj}

theorem Bundle.combine (h' : Bundle M κ μ T P D η)
    (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (w : M.mem M.omega κ)
    (su : M.sub u e) (sv : M.sub v e) (x : M.obj)
    (mh : M.Map h T (M.power D)) (events : ∀ z, M.mem z T → M.atPair η z (M.app h z))
    (c : Fan M F d π κ μ B S L T D η y ρ i ν f) (r' : Request M B ν j)
    (c' : Fan M F d π κ μ B S L T D η y' ρ' i' ν' f') (r'' : Request M B ν' j') :
    ∃ X, M.mem X μ ∧ ∀ a, Rising M a κ X →
      (∃ b, Walk M κ D x e u v h a b) ∧
      Handled M F d π κ ρ i j a f ∧ Handled M F d π κ ρ' i' j' a f' := by
  obtain ⟨X,hx,k'⟩ := h'.common u₀ w su sv x mh events
  obtain ⟨Y,hy,sy⟩ := c.handle o u₀ r'
  obtain ⟨Z,hz,sz⟩ := c'.handle o u₀ r''
  obtain ⟨W,hw,wy,wz⟩ := u₀.inter _ _ hy hz
  obtain ⟨I,hi,ix,iw⟩ := u₀.inter _ _ hx hw
  exact ⟨I,hi,fun _ rs => ⟨h'.walk o u₀ w su sv mh hx (rs.weaken ix) k',
    sy _ ((rs.weaken iw).weaken wy),sz _ ((rs.weaken iw).weaken wz)⟩⟩

def United (M : ZFCModel.{0}) (κ π F d k r s Q J : M.obj) :=
  ∃ μ B S L T P D η, Ultra M κ μ ∧ Normal M κ μ ∧ Bundle M κ μ T P D η ∧
  Decides M D η ∧ Index M F d π κ μ B L ∧ Dictionary M F d κ μ B S ∧
  Interprets M F d k r s Q (Supported M F d π κ μ B S L T D η) ∧
  Interprets M F d k s r J (Supported M F d π κ μ B S L T D η) ∧
  (∀ n m z z' p E R, M.mem n M.omega → M.mem m M.omega →
    M.mem z T → M.mem z' T → Length M z n → Length M z' m →
    M.sub E D → M.sub R D → Rising M p n m →
    (∀ s t, Rising M s n κ → Rising M t m κ → Change M t p s →
      (M.atPair E z s ↔ M.atPair R z' t)) →
    (M.atPair η z E ↔ M.atPair η z' R)) ∧
  ∀ e u v x h, M.sub u e → M.sub v e → M.Map h T (M.power D) →
    (∀ z, M.mem z T → M.atPair η z (M.app h z)) →
    ∀ y ρ i ν f j, Fan M F d π κ μ B S L T D η y ρ i ν f → Request M B ν j →
    ∀ y' ρ' i' ν' f' j', Fan M F d π κ μ B S L T D η y' ρ' i' ν' f' → Request M B ν' j' →
    ∃ a b, Rising M a κ κ ∧ Walk M κ D x e u v h a b ∧
      Handled M F d π κ ρ i j a f ∧ Handled M F d π κ ρ' i' j' a f'

theorem unite (m₀ : M.Map d F M.omega) (di : M.InjOn d F)
    (o : M.Ordinal κ) (w : M.mem M.omega κ) (j₀ : Joint M κ π F d k r s Q J) :
    United M κ π F d k r s Q J := by
  obtain ⟨μ,B,S,L,Z,β,u₀,l,idx,_,dict,prod,bd,_,_,g₁,g₂⟩ := j₀
  obtain ⟨T,P,D,η,h'⟩ := bundle M κ μ
  have eq := funext (fun y => propext (h'.equiv (S := S) o u₀ l w m₀ di idx prod bd y))
  rw [eq] at g₁ g₂
  refine ⟨μ,B,S,L,T,P,D,η,u₀,l,h',h'.decisions o u₀ l w,idx,dict,g₁,g₂,?_,?_⟩
  · intro n m z z' p E R hn hm hz hz' l₁ l₂ e' r' rise test
    rw [h'.row hz l₁ e',h'.row hz' l₂ r']
    exact project o u₀ l w hn hm rise test
  intro e u v x h su sv mh ev y ρ i ν f j c r' y' ρ' i' ν' f' j' c' r''
  obtain ⟨X,hx,a'⟩ := h'.combine o u₀ w su sv x mh ev c r' c' r''
  obtain ⟨a,ra⟩ := long o u₀ hx
  obtain ⟨⟨b,walk⟩,rst⟩ := a' a ra
  exact ⟨a,b,ra.weaken (u₀.sets _ hx),walk,rst⟩

end IU13B1.Views
