import B2PatternComparisons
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


theorem adjacentLabels.chain (a : adjacentLabels V L I J X W d)
    (p₀ : fixedFrame V L I J U F)
    (off : ∀ i, V.mem i V.omega → ¬ V.mem i X → V.Ordinal (V.app W i)) :
    ∀ n, V.mem n V.omega → labelAll V I J X W d V.omega n := by
  obtain ⟨Z,s'⟩ := V.cut V.omega (push I (push J (push X (push W (push d (V.env V.omega))))))
    (fun s => ¬labelAll V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 0))
    (by unfold labelAll labelLink StageArrow; sets16410)
  change ∀ n, V.mem n Z ↔ V.mem n V.omega ∧ ¬labelAll V I J X W d V.omega n at s'
  intro n nw
  by_contra bad
  obtain ⟨t,m,q⟩ := V.laws.foundation Z (nonempty_set ((s' n).mpr ⟨nw,bad⟩))
  obtain ⟨tw,no⟩ := (s' _).mp m
  apply no
  apply (a.allAt p₀ tw).mpr
  intro i e iw it ar
  rcases omega_split tw with rfl|⟨k,kw,rfl⟩
  · exact (V.laws.empty_spec _ (p₀.forward _ _ it)).elim
  obtain ⟨j,p⟩ := p₀.pred _ kw
  have l := p₀.forward _ _ p.1
  have jw := V.omega_ord.1 _ tw _ l
  rcases p.2 _ it with rfl|ij
  · exact a.step _ _ _ iw kw p ar
  have old : labelAll V I J X W d V.omega j := by
    by_contra c
    exact q j l ((s' j).mpr ⟨jw,c⟩)
  obtain ⟨f,r⟩ := p₀.diagram.arrow _ _ iw jw (.inr ij)
  obtain ⟨g,w⟩ := p₀.diagram.arrow _ _ jw tw (.inr p.1)
  exact a.compose p₀ off iw jw tw ij p.1 r w ar
    ((a.allAt p₀ jw).mp old i f iw ij r) (a.step _ _ _ jw kw p w)

end IU13B2.Dyadic.InternalTree.Loom
