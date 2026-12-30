import B2CoveredComparison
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

theorem descentBook.lowest (h : descentBook G a₀ X ξ τ W A j B K L Q)
    (oj : V.Ordinal j) (a : V.atPair K (V.ordered f m) (V.succ τ)) :
    ∀ r, ¬ V.atPair Q m r := by
  intro r p
  obtain ⟨_,_,ma,ra,q⟩ := h.rule.1 _ p
  obtain ⟨rfl,rfl⟩ := ordered_inj q
  obtain ⟨_,match₀⟩ := (h.rule.2 _ _ ma ra).mp p
  obtain ⟨fs,_,az,_⟩ := (h.upper _ _ _).mp a
  obtain ⟨β,b,k,_,g⟩ := match₀.at_upper (ordinal_succ_native oj) fs az a
  have u := ((h.reply _ _ _).mp g).2.2.2.1
  rcases (V.mem_succ _ _).mp b with l|rfl
  · exact not_self ((ord_mem (ordinal_succ_native oj) k).1 _ u _ l)
  exact not_self u

def noShift (V : ZFCModel.{0}) (δ W Q m : V.obj) :=
  ∀ Z κ ℓ θ F R Y j, NominalIssuer V δ W Z κ ℓ θ F R Y j →
    ∀ r, ¬ V.atPair (V.app j Q) (V.app j m) r

theorem descentBook.lowest_shift (h : descentBook G a₀ X ξ τ W A j B K L Q)
    (oj : V.Ordinal j) (a : V.atPair K (V.ordered f m) (V.succ τ)) :
    noShift V δ a₀.H Q m := by
  intro Z κ ℓ θ F R Y j' e r z
  obtain ⟨sub,_⟩ := h.section e.h m
  have ma := ((h.upper _ _ _).mp a).2.1
  have tx := e.r.trans e.θo (at_top _ _)
  have qx := issuer_under_top e sub
  have zm := (ord_mem e.h.1.1 e.kδ).1 _ e.ωκ _ V.laws.infinity.1.1
  have zx := issuer_below e _ (e.v.ordinals e.h.1.1 (at_top _ _) _
    (e.h.1.1.1 _ e.kδ _ zm))
  have s : ∀ x, V.atPair Q m x ↔ V.mem x V.empty :=
    fun x => iff_of_false (h.lowest oj a _) (V.laws.empty_spec x)
  have u := (section_image e.el tx e.ty qx (issuer_below e _ ma) zx s _
    (Emb.edge_mem e.ty (e.el.1.2 _ qx).1 z)).mp z
  rw [e.fixed _ zm] at u
  exact V.laws.empty_spec _ u

end IU13B2.Dyadic.InternalTree.Loom
