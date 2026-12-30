import B2NeighborBranch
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

/-- In the actual policy the next retained upper width may outrun
    any one previously chosen small carrier. -/
theorem tagPolicy.outside
    (z : tagPolicy G a₀ d c X ξ τ W A₀ j K L xx RR PP II JJ)
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (p₀ : prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b)
    (l : Woodin V δ) (s₀ : entrySymbol G c) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (w : entryBack a₀.emb ξ X xx yy ii ww (V.succ n) u v T)
    (fs : V.Map f n ξ) (ft : V.sub f T)
    (pn : V.mem p V.omega) (nw : V.mem n V.omega)
    (k₀ : a₀.ext.mem kk a₀.ext.omega) (k₁ : a₀.ext.mem (a₀.emb.j p) (a₀.ext.succ kk))
    (k₂ : a₀.ext.mem (a₀.emb.j n) (a₀.ext.succ kk))
    (k₃ : a₀.ext.mem (a₀.ext.app II kk) a₀.ext.omega)
    (prev : ∃ η₀ i b T, moveTag a₀.ext (a₀.ext.app a₀.F (a₀.ext.app II (a₀.emb.j p))) η₀ i (a₀.emb.j n) b T ∧
      takeBits a₀.ext (a₀.emb.j v) (a₀.emb.j n) b)
    (val : a₀.emb.j (V.ordered μ Y) = a₀.ext.app JJ (a₀.emb.j p))
    (row : highRow G a₀ d X f τ W A₀ j i L β μ Y)
    (e₀ : a₀.ext.mem oo a₀.ext.omega) (o : V.Ordinal θ) (dt : V.mem δ θ)
    {M₀ : V.obj} (sm : V.mem M₀ (V.app a₀.H δ)) :
    ∃ e m, a₀.ext.mem oo e ∧ a₀.ext.atPair RR (a₀.ext.app PP (a₀.ext.succ kk)) (a₀.ext.app a₀.F e) ∧
      retainedOffer G a₀ d c X ξ τ W A₀ K L xx II JJ kk (a₀.emb.j m) ∧
      highLetter G a₀ d c X ξ τ W A₀ j i K L Q θ T (V.succ n) p v m e ∧
      ∃ κ N, moveTag V m κ p (V.succ n) v N ∧ ¬ V.sub κ M₀ := by
  obtain ⟨ρ,q,bnd⟩ := (a₀.levelsOk.2 _ (at_top _ _) _).mp sm
  obtain ⟨b,bw,late⟩ := lengthRead.visible d₀ e₀ q l.1
  obtain ⟨e,m,lt,entry,retained,letter⟩ :=
    z.highChild h p₀ l s₀ d₀ w fs ft pn nw k₀ k₁ k₂ k₃ prev val row bw o dt
  have keep := letter
  obtain ⟨_,κ,N,_,_,_,_,hit,tg,_⟩ := keep
  obtain ⟨after,above⟩ := late _ _ hit.1 lt hit.2.2.2
  refine ⟨e,m,after,entry,retained,letter,κ,N,tg,fun bad => ?_⟩
  exact not_self (ordinal_in_actual_rank l.1.1.1 a₀.levelsOk (below_top q)
    (ord_mem l.1.1.1 q) (bnd _ (bad _ above)))


end IU13B2.Dyadic.InternalTree.Loom
