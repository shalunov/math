import B2OwnReplySymbol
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



theorem lowerSymbol.decode (cs : lowerSymbol G c)
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Inaccessible V δ)
    (tag : moveTag V m κ p n v N) (act : V.atPair K (V.ordered f m) α)
    (nk : V.mem ν κ)
    (par : rowParams G ν E Y z) (zm : V.Map z V.omega (V.app a₀.H κ))
    (w : ∀ x, V.mem x E ↔ V.Map x V.omega (V.app a₀.H ν))
    (r : ∀ c z, V.atPair Y c z → V.mem c G.C ∧ V.Map z V.omega (V.app a₀.H ν))
    (hit : V.atPair N c z)
    (sm : V.mem (V.ordered ν Y) (V.app a₀.H δ)) :
    ∃ β, V.atPair L (V.ordered f (V.ordered ν Y)) β ∧ V.mem (V.succ (V.succ β)) α := by
  obtain ⟨m₀,_,aj,_⟩ := (h.book.upper _ _ _).mp act
  obtain ⟨ta,t⟩ := h.book.upperRow tag act
  have s := a₀.levelsOk
  have o := ordinal_succ_native h.arena.large.matching.1
  have oa := ord_mem o aj
  have ar := h.arena
  have base : playBase G δ (V.ordered X f) τ W A₀ :=
    ⟨ar.rank,ar.lower,ar.woodin,t.pushed s hit,ar.inputs⟩
  obtain ⟨U,D,_,d,v,_⟩ := t.values base l s (ordinal_succ_native oa) (at_top _ _) ta
  obtain ⟨P,y,rfl⟩ := d.localRank
  obtain ⟨_,fr⟩ := d.truth
  have zero := base.rank.1 _ base.large _ (l.1.1.1 _ l.2.1 _ V.laws.infinity.1.1)
  have zv := base.stages.ordinals base.rank (at_top _ _) _ zero
  have u := (cs.2 fr (y.trans d.height (at_top _ _)) (d.contains _ zv) v zm).mp hit
  obtain ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12⟩ := par
  have q₁ := (rawLower.read zm z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12).mp u
  obtain ⟨β,tb,ba,r'⟩ := lowerIn.decode base l s (l.1.1.1 _ t.1 _ nk) h.floor oa y
    q₁ w (fun _ _ _ _ => Iff.rfl) r
  have b₀ := oa.1 _ ba _ (at_top _ _)
  have b₁ := oa.1 _ b₀ _ (below_top (at_top _ _))
  exact ⟨_,(h.book.reply _ _ _).mpr ⟨m₀,sm,o.1 _ aj _ b₁,tb,
    _,_,ν,Y,_,_,_,rfl,rfl,rfl,rfl,rfl,r'⟩,b₀⟩


end IU13B2.Dyadic.InternalTree.Loom
