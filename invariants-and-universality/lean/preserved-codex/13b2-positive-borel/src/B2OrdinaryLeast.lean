import B2OrdinaryRegular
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


theorem firstRegular.existsAbove (o : V.Ordinal p) (w : V.mem V.omega p) (z : V.obj) :
    ∃ x, firstRegular V p z x := by
  obtain ⟨x,c⟩ : ∃ x, nextRegular V p z x := by
    by_cases b : V.Ordinal z
    · rcases V.ord_compare o b with e|e
      · obtain ⟨_,χ,k,_,_,r,f⟩ := fixedRegularBoundary o w
        have t := Fragment.regular k r
        rcases ord_trichotomy_native b o with rfl|a|a
        · exact ⟨χ,f,fun _ => f,t⟩
        · exact ⟨χ,f,fun _ => t.1.1.1 _ f _ a,t⟩
        exact (IU16410.not_self V _ (e _ a)).elim
      obtain ⟨_,χ,k,_,_,r,f⟩ := fixedRegularBoundary b (b.1 _ e _ w)
      have t := Fragment.regular k r
      exact ⟨χ,t.1.1.1 _ f _ e,fun _ => f,t⟩
    obtain ⟨_,χ,k,_,_,r,f⟩ := fixedRegularBoundary o w
    exact ⟨χ,f,fun t => (b t).elim,Fragment.regular k r⟩
  obtain ⟨D,l⟩ := V.cut (V.succ x) (push p (V.env z))
    (fun s => nextRegular V (s 1) (s 2) (s 0)) (by apply nextRegular.definable)
  change ∀ y, V.mem y D ↔ V.mem y (V.succ x) ∧ nextRegular V p z y at l
  obtain ⟨y,b,q⟩ := V.laws.foundation D (nonempty_set ((l _).mpr ⟨at_top _ _,c⟩))
  obtain ⟨m,t⟩ := (l _).mp b
  exact ⟨_,t,fun u a r => q _ a ((l _).mpr ⟨(ordinal_succ_native c.2.2.1.1).1 _ m _ a,r⟩)⟩

end IU13B2.Dyadic.InternalTree.Loom
