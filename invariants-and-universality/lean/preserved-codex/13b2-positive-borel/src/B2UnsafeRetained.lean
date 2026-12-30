import B2HighOpening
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

/-- A concrete two-letter prefix on the same tapes. The opening and
    the low reply are legal. The retained child admits no shifted answer.
    The two total maps just record the values of this finite history. -/
def unsafePrefix (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X ξ τ W A j K L Q : V.obj) (x : a.ext.obj) :=
  ∃ I J e m r m', a.ext.Map I a.ext.omega a.ext.omega ∧
    a.ext.Map J a.ext.omega (a.emb.j (V.app a.H δ)) ∧
    a.ext.app a.F (a.ext.app I a.ext.empty) = a.emb.j m ∧
    rootOffer G a d c X τ W A j K (a.emb.j m) ∧
    a.emb.j r = a.ext.app J a.ext.empty ∧ V.atPair Q m r ∧
    a.ext.mem e a.ext.omega ∧ a.ext.mem (a.ext.app I a.ext.empty) e ∧
    a.ext.app a.F e = a.emb.j m' ∧
    a.ext.mem (a.ext.app (a.emb.j d) (a.emb.j m)) (a.ext.app (a.emb.j d) (a.emb.j m')) ∧
    retainedOffer G a d c X ξ τ W A K L x I J a.ext.empty (a.emb.j m') ∧ noShift V δ a.H Q m'

theorem descentBook.unsafePrefixAt
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (p₀ : prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b)
    (l : Woodin V δ) (s₀ : entrySymbol G c) (q : cofinalSystems a₀ d)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (g : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy) :
    unsafePrefix G a₀ d c X ξ τ W A₀ j K L Q xx := by
  obtain ⟨_,_,proj⟩ := sectionLevels.passes.mpr g
  have w₀ := a₀.ext.laws.infinity.1.1
  obtain ⟨_,w,_⟩ := proj _ w₀
  obtain ⟨_,w',_⟩ := proj _ (a₀.ext.laws.infinity.1.2 _ w₀)
  obtain ⟨e,m,Y,ew,_,_,read,r₀,legal,at₀⟩ := h.rootSupply p₀ l s₀ q d₀ w w₀
  have b₁ := ((h.reply _ _ _).mp at₀).2.1
  obtain ⟨I,a⟩ := intrinsic_seed_constant_map (D := a₀.ext.omega) ew
  obtain ⟨J,z⟩ := intrinsic_seed_constant_map (D := a₀.ext.omega) ((a₀.emb.mem _ _).mpr b₁)
  have idx := map_at a.1.map (a.2 _ w₀)
  have val := (map_at z.1.map (z.2 _ w₀)).symm
  have hit : a₀.ext.app a₀.F (a₀.ext.app I a₀.ext.empty) = a₀.emb.j m := by rwa [idx]
  have root := r₀
  obtain ⟨κ,N,p,eq,_⟩ := r₀
  obtain ⟨e',m',t⟩ := h.lowChild p₀ l s₀ d₀ w' (a.1.map.2 _ w₀).1 (κ := κ) (p := p) (N := N)
    (a₀.emb.inj _ _ eq) hit val at₀
  exact ⟨I,J,e',m,_,m',a.1.map,z.1.map,hit,root,val,legal,t⟩

end IU13B2.Dyadic.InternalTree.Loom
