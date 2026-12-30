import B2SubTypes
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

open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}

structure descentBook (G : SharpEMDecoder V) (a : actualAlphabet V δ) (X ξ τ W A j S K L Q : V.obj) : Prop where
  words : ∀ n f, V.mem n V.omega → V.Map f n ξ → V.mem f S
  upper : ∀ f m α, V.atPair K (V.ordered f m) α ↔ V.mem f S ∧ V.mem m (V.app a.H δ) ∧
    V.mem α (V.succ j) ∧ upperCode V V.omega V.empty δ a.H G.C (V.app W τ) A X τ (V.ordered f m) α ∧
    ∃ κ pred n v N, m = V.ordered κ (V.ordered (V.ordered pred (V.ordered n v)) N) ∧
      V.mem n V.omega ∧ V.Map f n ξ ∧ (n = V.empty → α = j)
  reply : ∀ f r β, V.atPair L (V.ordered f r) β ↔ V.mem f S ∧ V.mem r (V.app a.H δ) ∧
    V.mem β (V.succ j) ∧ replyCode V V.omega V.empty δ a.H G.C (V.app W τ) A X τ (V.ordered f r) β
  rule : V.Rel (V.app a.H δ) (V.app a.H δ) Q (replySubtype V (V.succ j) K L S)

theorem descentBook.make (G : SharpEMDecoder V) (a : actualAlphabet V δ) (X ξ τ W A j : V.obj) :
    ∃ B K L Q, descentBook G a X ξ τ W A j B K L Q := by
  obtain ⟨Z,z⟩ := V.cartesian V.omega ξ
  obtain ⟨K₀,L,g⟩ := fragmentTables.make G δ a.H (V.app W τ) A X τ (V.power Z) (V.app a.H δ) (V.succ j)
  obtain ⟨K,c⟩ := tagSpec.make V ξ j K₀ (V.power Z) (V.app a.H δ) (V.succ j)
  obtain ⟨Q,q⟩ := replySubtype.relation V (V.succ j) K L (V.power Z) (V.app a.H δ)
  refine ⟨_,K,L,Q,?_,?_,g.reply,q⟩
  · intro n f nw nf
    apply (V.laws.power_spec _ _).mpr
    intro e v
    obtain ⟨k,m,rfl⟩ := nf.1 _ v
    exact (product_entry z _ _).mpr ⟨V.omega_ord.1 _ nw _ m,(nf.2 _ m).1⟩
  intro f m α
  rw [c]
  constructor
  · rintro ⟨u,h,l,k,_,_,κ,_,_,N,p,_,n,v,e,d,rfl,rfl,rfl,w,b,t⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    exact ⟨u,h,l,((g.upper _ _ _).mp k).2.2.2,κ,p,n,v,N,d,w,b,t⟩
  rintro ⟨u,h,l,k,κ,p,n,v,N,d,w,b,t⟩
  exact ⟨u,h,l,(g.upper _ _ _).mpr ⟨u,h,l,k⟩,f,m,κ,_,_,N,p,_,n,v,rfl,d,rfl,rfl,rfl,w,b,t⟩


end IU13B2.Dyadic.InternalTree.Loom
