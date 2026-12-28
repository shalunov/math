import ShuttleGroundName
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

open IU13B1.Large

theorem translated_level (e : Inclusion V E) (o : V.Ordinal α) (v : levels V α H)
    (d : V.mem x (V.app H α))
    {F' Y' g' : E.obj} (h : Read.Evaluation E (e.j (V.app H α)) F' Y' g')
    (z : E.Ordinal (E.app g' (e.j x))) : E.mem (E.app g' (e.j x)) (e.j α) := by
  obtain ⟨_,m⟩ := v.1
  have a := lift_map e m
  obtain ⟨B,i⟩ := E.cut (e.j (V.succ α)) (push (e.j H) (E.env g'))
    (fun s => ∃ y t z, E.atPair (s 1) (s 0) y ∧ E.mem t y ∧ E.atPair (s 2) t z ∧
      E.Ordinal z ∧ ¬ E.mem z (s 0)) (by
        repeat first | apply dRankOrdinal | apply ZFCModel.D.atom | apply ZFCModel.D.atPair |
          apply ZFCModel.D.some | apply ZFCModel.D.both | apply ZFCModel.D.neg)
  change ∀ b, E.mem b B ↔ E.mem b (e.j (V.succ α)) ∧
    ∃ y t z, E.atPair (e.j H) b y ∧ E.mem t y ∧ E.atPair g' t z ∧ E.Ordinal z ∧ ¬ E.mem z b at i
  have bad (b) (b₀ : V.mem b (V.succ α)) (u) (u₀ : V.mem u (V.app H b))
      (r : E.Ordinal (E.app g' (e.j u))) (n : ¬ E.mem (E.app g' (e.j u)) (e.j b)) :
      E.mem (e.j b) B := (i _).mpr ⟨(e.mem _ _).mpr b₀,_,_,_,
    (e.graph _ _ _).mpr (m.2 _ b₀).2,(e.mem _ _).mpr u₀,
    (h.map.2 _ ((e.mem _ _).mpr (v.sub_top o b₀ _ u₀))).2,r,n⟩
  by_contra n
  obtain ⟨b,b₀,l⟩ := E.laws.foundation B
    (fun w => E.laws.empty_spec _ (w ▸ bad _ (at_top _ _) _ d z n))
  obtain ⟨b₁,y,t,u,r,w,k,u₀,s⟩ := (i _).mp b₀
  obtain ⟨b',j,rfl⟩ := (e.members _ _).mp b₁
  have eq := (map_at a r).symm.trans (lift_app e m j)
  subst y
  obtain ⟨t',t₀,rfl⟩ := (e.members _ _).mp w
  have o' := v.sub_top o j _ t₀
  obtain ⟨c,p,q⟩ := (v.2 _ j _).mp t₀
  have c₀ := below_top (below_le o j p)
  have sub : E.sub u (e.j c) := by
    intro i' n'
    have t₁ := ord_mem u₀ n'
    rw [←map_at h.map k,h.rule _ ((e.mem _ _).mpr o')] at n'
    obtain ⟨y',m',rfl⟩ := n'
    obtain ⟨y₀,d',rfl⟩ := (e.members _ _).mp (Read.stays h.trans ((e.mem _ _).mpr o') m')
    obtain ⟨p₀,_,v₀⟩ := m'
    have y₁ : V.mem y₀ (V.app H c) := by
      apply (e.mem _ _).mp
      have k₀ := (transferSub e _ _).mpr q _ v₀
      have tr : E.isTrans (e.j (V.app H c)) := by
        intro s₀ u₁ s₁ u₂
        obtain ⟨_,y₂,rfl⟩ := (e.members _ _).mp u₁
        obtain ⟨_,y₃,rfl⟩ := (e.members _ _).mp u₂
        exact (e.mem _ _).mpr (v.trans o c₀ _ y₂ _ y₃)
      exact (Fragment.components tr k₀).1
    exact Classical.byContradiction fun k₁ =>
      l _ ((e.mem _ _).mpr p) (bad _ c₀ _ y₁ t₁ k₁)
  apply s
  rcases ord_cases u₀ (ordinal_up e (ordinal_le o c₀)) with e'|e'|e'
  · rw [e']
    exact (e.mem _ _).mpr p
  · exact (ordinal_up e (ordinal_le o j)).1 _ ((e.mem _ _).mpr p) _ e'
  exact (not_self (sub _ e')).elim

end IU13B2.Dyadic.InternalTree.Loom
