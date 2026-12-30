import B2PolicyMovesGuard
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


variable {g₀ M₀ : V.obj} {r₀' : localMove V δ a₀.H Z κ ℓ θ R M₀ g₀ (V.app a₀.H η)}
/-- A width seen as inaccessible by the shifted model suffices. The check
    descends along the very same earlier action, even at the larger
    intermediate cut used to move the offer. -/
theorem rootedAction.guardedDirectory
    (act : rootedAction r₀' X T i)
    (frame : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M₀ g₀ r₀')
    (l : Woodin V δ) (wide : ampleCarrier V δ a₀.H X) (tower : stageTower V X)
    (hℓ : Inaccessible V ℓ)
    {r : localMove V δ a₀.H Z κ ℓ θ R M₀ g₀ (V.app a₀.H σ)}
    (cut : fixedSlice r r₀') (a : Inaccessible V σ) (ed : V.mem σ δ)
    (ks : V.mem κ ν) (s : V.mem ν σ) (source : V.mem ℓ σ) :
    ∀ w, V.mem w (V.app r.f ν) → V.mem μ w → widthGuard V T V.omega w → sharedSeed V r.T μ w := by
  have rp := frame.mounted.expand cut
  have read := frame.reads
  have o := r.issuer.θo
  have dt := r.issuer.δθ
  have v := a₀.levelsOk
  have oδ := l.1.1.1
  have lt := oδ.1 _ ed _ s
  have small := column_level v ed
  obtain ⟨C,c₀⟩ := earlierWidths.make V δ κ
  obtain ⟨σ₁,lg,sd,es,qs,_⟩ := a₀.highRank l small ed
  obtain ⟨C',c'⟩ := earlierWidths.make V δ ν
  obtain ⟨D,d',dir⟩ := c'.returnDirectoryOf l.1 v o dt (column_level v sd)
    (v.trans oδ (below_top sd)) (v.ordinals oδ (below_top sd) _ (lg.1.1.1 _ es _ s)) lt
  obtain ⟨ρ,b,rd,sc,dx,_⟩ := a₀.highRank l d' sd
  have tr := v.trans oδ (below_top rd)
  have ax := (v.2 _ (below_top rd) _).mpr ⟨_,sc,fun _ u => u⟩
  have qx := tr _ ax _ qs
  obtain ⟨t,t₀⟩ := r.enlarge qx (column_level v rd) tr
  have y := v.ordinals oδ (below_top ed) _ s
  obtain ⟨U,u⟩ := v.restrict oδ ed
  obtain ⟨H',h'⟩ := v.restrict oδ rd
  have e := v.agree u oδ (below_top ed) (at_top _ _)
  have b' := v.agree h' oδ (below_top rd) (at_top _ _)
  have in₀ : V.mem C (V.app a₀.H σ) := by
    rw [e]
    exact rank_subset_mem u (u.ordinals a.1.1 (at_top _ _) _ (a.1.1.1 _ s _ ks))
      (fun k m => ((c₀ k).mp m).1)
  have hit := ((r.jumps rp.source).2.2.2 _ in₀ _ rp.late).mpr (read _ c₀)
  have seq : ∀ k, V.mem k C → ∀ w, V.mem w ν → V.mem k w →
      widthGuard V (V.app a₀.H ρ) V.omega w → sharedOffer V (V.app a₀.H ρ) V.omega (V.app a₀.H σ) k w := by
    intro k m w wk kw can
    obtain ⟨u₀,h₀⟩ := (c₀ _).mp m
    have mc := (c' k).mpr ⟨(ord_mem a.1.1 s).1 _ ks _ u₀,h₀⟩
    exact (dir k mc w wk kw).sharedAt dx b h' b' qs qx a u e
      (a.1.1.1 _ s _ wk) ((V.laws.pair_spec _ _ _).mpr (.inl rfl)) can
  have kr := tr _ qx _ rp.source
  have kρ := stageLevel.root b h' (ord_mem oδ r.issuer.kδ) (b' ▸ kr)
  have cl := t.countablyClosed h' b b' kρ (t.inaccessibleExact h' b b' kρ hℓ)
  have q₀ : chartBase V (V.app a₀.H σ) := e.symm ▸ chartBase.rank a u
  have z₀ : chartBase V (V.app a₀.H ρ) := b'.symm ▸ chartBase.rank b h'
  have m₀ : chartLists V (V.app a₀.H ρ) := ⟨tr,z₀.omega,z₀.insert,z₀.ranges⟩
  have u₀ := q₀.lists r.before r.after r.step
  rw [t₀.target] at u₀
  intro w p m guard₀
  have lr := b.1.1.1 _ sc _ (lg.1.1.1 _ es _ source)
  obtain ⟨_,_,c,cr⟩ := act.restrict wide tower hℓ lr rd b (t₀.chain cut)
  have small := (c.arrow.1.2 _ (wide.contains _ (column_level v rd))).1
  rw [← cr.image] at small
  rw [t₀.target]
  exact sharedOffer.guardedMove t.step m₀ (z₀.lists tr t.after t.step) qx (tr _ qx _ in₀)
    (tr _ qx _ y) u₀ cl seq (μ:=μ) (by rwa [← t₀.acts _ in₀]) (by rwa [← t₀.acts _ y]) m (guard₀.narrow (c.target _ small))

end IU13B2.Dyadic.InternalTree.Loom
