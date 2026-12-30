import B2DiagramSecondHull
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



theorem fixedRegularBoundary (o : V.Ordinal β) (w : V.mem V.omega β) :
    ∃ k χ, V.InfiniteCard k ∧ V.sub k β ∧ V.AtMost β k ∧ Fragment.Boundary V k χ ∧ V.mem β χ := by
  obtain ⟨C,p⟩ := V.cut (V.succ β) (V.env β) (fun s => V.AtMost (s 1) (s 0)) (by sets16410)
  change ∀ x, V.mem x C ↔ V.mem x (V.succ β) ∧ V.AtMost β x at p
  have z := (p β).mpr ⟨(V.mem_succ _ _).mpr (.inr rfl),sub_bound (fun _ v => v)⟩
  obtain ⟨k,h,t⟩ := V.laws.foundation _ (nonempty_set z)
  obtain ⟨u,g⟩ := (p _).mp h
  have ko : V.Ordinal k := ((V.mem_succ _ _).mp u).elim (ord_mem o) (fun e => e.symm ▸ o)
  have s : V.sub k β := ((V.mem_succ _ _).mp u).elim (o.1 _) (fun e _ m => e ▸ m)
  have r : V.InfiniteCard k := by
    refine ⟨⟨ko,fun b v e => t _ v ((p _).mpr ⟨(V.mem_succ _ _).mpr (.inl (s _ v)),
      ZFCModel.trans g (sym_bound e)⟩)⟩,?_⟩
    rcases V.ord_compare V.omega_ord ko with l|l
    · left
      have j' := (V.ord_compare ko V.omega_ord).resolve_right fun v =>
        smaller V.omega_card v (ZFCModel.trans (sub_bound (o.1 _ w)) g)
      exact V.laws.ext _ _ fun i => ⟨l i,j' i⟩
    exact .inr l
  obtain ⟨χ,b⟩ := Fragment.boundary r
  exact ⟨_,_,r,s,g,b,(V.ord_compare o b.next.1.1).resolve_left fun u' =>
    b.above (ZFCModel.trans (sub_bound u') g)⟩


end IU13B2.Dyadic.InternalTree.Loom
