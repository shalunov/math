import B2AxisLimits
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}

structure twinBank (V : ZFCModel.{0}) (κ γ ξ D₀ D₁ : V.obj) : Prop where
  left : V.Map D₀ ξ κ
  right : V.Map D₁ ξ γ
  full : ∀ a b, V.mem a κ → V.mem b γ →
    ∃ i, V.mem i ξ ∧ V.atPair D₀ i a ∧ V.atPair D₁ i b

theorem twinBank.make (V : ZFCModel.{0}) (κ γ : V.obj) :
    ∃ ξ D₀ D₁, V.Ordinal ξ ∧ twinBank V κ γ ξ D₀ D₁ := by
  obtain ⟨C,p⟩ := V.cartesian κ γ
  obtain ⟨ξ,o,g,m,l,t⟩ := V.laws.choice C
  obtain ⟨_,r⟩ := V.relate ξ κ (push γ (V.env g))
    (fun s => ∃ b z, V.mem b (s 2) ∧ z = V.ordered (s 1) b ∧ V.atPair (s 3) z (s 0))
    (by sets16410)
  obtain ⟨_,s⟩ := V.relate ξ γ (push κ (V.env g))
    (fun s => ∃ a z, V.mem a (s 2) ∧ z = V.ordered a (s 1) ∧ V.atPair (s 3) z (s 0))
    (by sets16410)
  have h (i) (w : V.mem i ξ) : ∃ a b, V.mem a κ ∧ V.mem b γ ∧ V.atPair g (V.ordered a b) i := by
    obtain ⟨u,v,rfl⟩ := t i w
    obtain ⟨a,b,z,k,e⟩ := (p _).mp v
    exact ⟨a,b,z,k,e ▸ (m.2 _ v).2⟩
  obtain ⟨D₀,d,u⟩ := select r (by
    intro i w
    obtain ⟨a,b,ha,hb,e⟩ := h i w
    exact ⟨a,ha,b,_,hb,rfl,e⟩)
  obtain ⟨D₁,c,v⟩ := select s (by
    intro i w
    obtain ⟨a,b,ha,hb,e⟩ := h i w
    exact ⟨b,hb,a,_,ha,rfl,e⟩)
  refine ⟨ξ,D₀,D₁,o,d,c,fun a b ha hb => ?_⟩
  let z := V.ordered a b
  have j := (product_entry p _ _).mpr ⟨ha,hb⟩
  have k := (m.2 _ j).1
  have same (a' b') (h₀ : V.mem a' κ) (h₁ : V.mem b' γ) (e : V.atPair g (V.ordered a' b') (V.app g z)) :=
    ordered_inj (M := V) (l _ _ ((product_entry p _ _).mpr ⟨h₀,h₁⟩) j (map_at m e))
  obtain ⟨b',_,wb,rfl,z₀⟩ := u _ k
  obtain ⟨a',_,wa,rfl,z₁⟩ := v _ k
  have eq₀ := (same _ _ (d.2 _ k).1 wb z₀).1
  have eq₁ := (same _ _ wa (c.2 _ k).1 z₁).2
  exact ⟨_,k,(congrArg (V.atPair D₀ (V.app g z)) eq₀).mp (d.2 _ k).2,
    (congrArg (V.atPair D₁ (V.app g z)) eq₁).mp (c.2 _ k).2⟩

theorem twinBank.image (ι : Inclusion V N₀) (p : twinBank V κ γ ξ D₀ D₁) :
    twinBank N₀ (ι.j κ) (ι.j γ) (ι.j ξ) (ι.j D₀) (ι.j D₁) := by
  refine ⟨lift_map ι p.left,lift_map ι p.right,?_⟩
  intro a b h k
  obtain ⟨_,u,rfl⟩ := (ι.members _ _).mp h
  obtain ⟨_,v,rfl⟩ := (ι.members _ _).mp k
  obtain ⟨i,m,l,r⟩ := p.full _ _ u v
  exact ⟨_,(ι.mem _ _).mpr m,(ι.graph _ _ _).mpr l,(ι.graph _ _ _).mpr r⟩

end IU13B2.Dyadic.InternalTree.Loom
