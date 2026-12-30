import B2CompactEncode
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
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


theorem lightIn.congr (l₀ : lightIn G B D X δ ν β J N)
    (e₀ : ∀ c x, V.mem c G.C → V.mem x J → (V.atPair N c x ↔ V.atPair R c x)) :
    lightIn G B D X δ ν β J R := by
  obtain ⟨U,a,E,b,T,v,h,i₁,i₂,i₃,i₄,g,r⟩ := l₀
  refine ⟨_,a,_,b,_,v,h,i₁,i₂,i₃,i₄,g,?_⟩
  intro c cc z zw
  obtain ⟨p,y,p₁,y₁,p₂,y₂,p₃,y₃,p₄,y₄,k,u,t,d,q,m⟩ := r _ cc _ zw
  exact ⟨_,y,_,y₁,_,y₂,_,y₃,_,y₄,k,u,t,d,q,(e₀ _ _ cc zw).symm.trans m⟩

def lightNext (V : ZFCModel.{0}) (B e o C EL ER ML MR Fl Fr Bdy P δ ν β W N : V.obj) :=
  ∃ X, V.mem X B ∧ ∃ f, V.mem f B ∧ ∃ g, V.mem g B ∧
    ∃ n, V.mem n B ∧ ∃ u, V.mem u B ∧ ∃ v, V.mem v B ∧
    ∃ a, V.mem a B ∧ ∃ b, V.mem b B ∧ ∃ y, V.mem y B ∧ ∃ Z, V.mem Z B ∧ ∃ D, V.mem D B ∧
    P = V.ordered X f ∧ V.sub f g ∧ a = V.ordered v g ∧ b = V.ordered u a ∧
    y = V.ordered n b ∧ V.mem y X ∧ Z = V.ordered X g ∧
    lightAt V B D e o C EL ER ML MR Fl Fr Bdy Z δ ν β W N

theorem lightNext.ticket (V : ZFCModel.{0}) (β P δ o e C EL ER ML MR Fl Fr Bdy ν W N : Nat) :
    relativeTicket V (fun B s => lightNext V B (s e) (s o) (s C) (s EL) (s ER) (s ML)
      (s MR) (s Fl) (s Fr) (s Bdy) (s P) (s δ) (s ν) (s β) (s W) (s N)) := by
  unfold lightNext
  iterate 11 apply relativeTicket.some
  iterate 7
    apply relativeTicket.both
    · first | apply relativeTicket.sub | apply relativeTicket.pair | apply relativeTicket.mem
  exact lightAt.ticket V 0 (e+11) (o+11) (C+11) (EL+11) (ER+11) (ML+11) (MR+11)
    (Fl+11) (Fr+11) (Bdy+11) 1 (δ+11) (ν+11) (β+11) (W+11) (N+11)

abbrev nextIn (G : SharpEMDecoder V) (B β X δ ν W N : V.obj) :=
  lightNext V B V.empty V.omega G.C G.EL G.ER G.ML G.MR G.Fl G.Fr G.Bdy X δ ν β W N

end IU13B2.Dyadic.InternalTree.Loom
