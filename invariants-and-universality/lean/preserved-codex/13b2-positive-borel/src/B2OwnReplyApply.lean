import B2OwnReplyStore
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



theorem firstBook.useLower
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Inaccessible V δ) (sym : lowerSymbol G c) (q₀ : lowerBendCode G q)
    (u₀ : V.sub (V.app a₀.H δ) D) (tr : V.isTrans D)
    (tag : moveTag V m κ p n v N) (act : V.atPair K (V.ordered f m) j)
    (m₀ : V.Map Z₀ V.omega (V.app a₀.H κ)) (args : bendArgs V Z₀ c) (at₀ : V.atPair N q Z₀)
    (reply : V.atPair L (V.ordered f (V.ordered ν Y)) j)
    (cd : V.mem χ δ) (cell : carriedCell V D (readKit G) ν Y χ z) :
    stretches V D δ V.omega κ N c χ z := by
  have s := a₀.levelsOk
  have ar := h.arena
  obtain ⟨oj,_,gj,_⟩ := ar.large.matching
  obtain ⟨tj,t⟩ := h.book.upperRow tag act
  have base : playBase G δ (V.ordered X f) τ W A₀ :=
    ⟨ar.rank,ar.lower,ar.woodin,t.pushed s at₀,ar.inputs⟩
  obtain ⟨_,_,_,d,r,_⟩ := t.values base l s (ordinal_succ_native oj) (at_top _ _) tj
  obtain ⟨P,y,rfl⟩ := d.localRank
  obtain ⟨_,fr⟩ := d.truth
  obtain ⟨_,diag,_⟩ := base.expose l s d
  have e := diag.contains _ (s.ordinals l.1.1 (at_top _ _) _ (l.1.1.1 _ l.2.1 _ V.laws.infinity.1.1))
  have tr₁ := y.trans d.height (at_top _ _)
  have bend := (q₀.2 fr tr₁ e r m₀ args).mp at₀
  obtain ⟨_,_,reply₁⟩ := h.book.replyLevel reply
  obtain ⟨β,bg,tb,t'⟩ := ar.relocate oj tj s reply₁
  have v₀ := rowLimit.ofNotLast ar.large.bound ar.large.height
    (ar.large.bound.1 _ ar.large.large _ l.2.1) ar.limit
  obtain ⟨_,_,zm,J,par,w⟩ := cell.read l s cd u₀ tr
  have enc := lowerIn.encode base l s v₀ h.floor.1 bg tb t'.1 t' w (fun _ _ _ _ => Iff.rfl) gj oj y
  obtain ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12⟩ := par
  have good := (rawLower.read (B:=V.app P (V.succ j)) (β:=j)
    (X:=V.ordered X f) (δ:=δ) zm z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12).mpr enc
  exact bend.allWidths (fun _ a => sym.2 fr tr₁ e r a) l s diag.contains zm good u₀ tr


end IU13B2.Dyadic.InternalTree.Loom
