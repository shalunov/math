import B2CompactReserve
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


theorem lightReserve.recover
    (a : lightReserve V D e d A) (iw : V.mem i d) (jw : V.mem j d)
    (u : lightStamp V D e d i x p) (v : lightStamp V D e d j y p) :
    i = j ∧ x = y := by
  have sub {k n x y} (h : lightStamp V D e d k x p) (g : lightStamp V D e d n y p)
      (n₀ : V.mem n d) : V.sub x y := by
    intro z q
    by_cases r : V.mem z D
    · rcases g.2.2 _ ((h.2.1 _ q).1 r) with w|⟨b,u,_,w⟩|⟨_,w⟩
      · exact (a.sep (ordered_inj w).1.symm).elim
      · rwa [(ordered_inj w).2]
      exact (w (a.payload _ r)).elim
    rcases g.2.2 _ ((h.2.1 _ q).2 r) with rfl|⟨b,_,l,rfl⟩|⟨m,_⟩
    · exact (r (a.index _ n₀)).elim
    · exact (r (a.payload _ l)).elim
    exact m
  refine ⟨?_,V.laws.ext _ _ (fun _ => ⟨sub u v jw _,sub v u iw _⟩)⟩
  rcases v.2.2 _ u.1 with w|⟨_,_,_,w⟩|⟨_,w⟩
  · exact (ordered_inj w).2
  · exact (a.sep (ordered_inj w).1).elim
  exact (w (a.index _ iw)).elim

end IU13B2.Dyadic.InternalTree.Loom
