import B2WidthLift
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


variable (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
variable (l : Woodin V δ) (symbol : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (o : V.Ordinal θ) (dt : V.mem δ θ)
    (pr : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy)
    (st : savedOpening G a₀ d c X τ W A₀ j i K L Q θ m κ N β μ Y Z II JJ)

include h l symbol d₀ o dt pr st in
theorem firstBook.inaccessibleReturn
    {g M : V.obj} (r : localMove V δ a₀.H Z κ ℓ θ R M g (V.app a₀.H η))
    (rp : shiftMount a₀ Q m κ μ Y Z θ (V.app a₀.H η) ℓ R M g F r)
    (a : Inaccessible V η) (ed : V.mem η δ)
    (ks : V.mem κ ν) (s : V.mem ν η)
    (read : ∀ C, earlierWidths V δ κ C → V.mem μ (V.app g C)) :
    Inaccessible V ℓ → ∀ w, V.mem w (V.app r.f ν) → V.mem μ w → Inaccessible V w → guardedSystem V r.T μ w := by
  intro hℓ
  have v := a₀.levelsOk
  have oδ := l.1.1.1
  have lt := oδ.1 _ ed _ s
  have small := column_level v ed
  obtain ⟨C,c₀⟩ := earlierWidths.make V δ κ
  obtain ⟨σ,lg,sd,es,qs,_⟩ := h.rankAfter l symbol d₀ o dt pr st small ed
  obtain ⟨C',c'⟩ := earlierWidths.make V δ ν
  obtain ⟨D,d',dir⟩ := c'.returnDirectoryOf l.1 v o dt (column_level v sd)
    (v.trans oδ (below_top sd)) (v.ordinals oδ (below_top sd) _ (lg.1.1.1 _ es _ s)) lt
  obtain ⟨χ,_,cd,sc,dx,_⟩ := h.rankAfter l symbol d₀ o dt pr st d' sd
  obtain ⟨P,p,z⟩ := earlierGraphs.make (V.app a₀.H σ) (V.app a₀.H χ) l.1 v (column_level v cd)
  obtain ⟨ρ,b,rd,cr,pr₀,_⟩ := h.rankAfter l symbol d₀ o dt pr st p cd
  have tr := v.trans oδ (below_top rd)
  have su := v.mono oδ (below_top rd) cr
  have ax := su _ ((v.2 _ (below_top cd) _).mpr ⟨_,sc,fun _ u => u⟩)
  have qx := tr _ ax _ qs
  obtain ⟨t,t₀⟩ := r.enlarge qx (column_level v rd) tr
  have y := v.ordinals oδ (below_top ed) _ s
  obtain ⟨U,u⟩ := v.restrict oδ ed
  obtain ⟨W',v'⟩ := v.restrict oδ sd
  obtain ⟨H',h'⟩ := v.restrict oδ rd
  have e := v.agree u oδ (below_top ed) (at_top _ _)
  have g' := v.agree v' oδ (below_top sd) (at_top _ _)
  have b' := v.agree h' oδ (below_top rd) (at_top _ _)
  have in₀ : V.mem C (V.app a₀.H η) := by
    rw [e]
    exact rank_subset_mem u (u.ordinals a.1.1 (at_top _ _) _ (a.1.1.1 _ s _ ks))
      (fun k m => ((c₀ k).mp m).1)
  have hit := ((r.jumps rp.source).2.2.2 _ in₀ _ rp.late).mpr (read _ c₀)
  have high := st.2.2.2.2.2.2.2.1.inaccessible l.1
  have seq : ∀ k, V.mem k C → ∀ w, V.mem w ν → V.mem k w →
      widthGuard V (V.app a₀.H ρ) V.omega w → guardedAttempt V (V.app a₀.H ρ) V.omega (V.app a₀.H η) k w P := by
    intro k m w wk kw can
    obtain ⟨u₀,h₀⟩ := (c₀ _).mp m
    have mc := (c' k).mpr ⟨(ord_mem a.1.1 s).1 _ ks _ u₀,h₀⟩
    exact (dir k mc w wk kw).guardedCuts z (v.trans oδ (below_top cd)) dx su b h' b'
      qs qx a u e (a.1.1.1 _ s _ wk) can k ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have kr := tr _ qx _ rp.source
  have kρ := stageLevel.root b h' (ord_mem oδ r.issuer.kδ) (b' ▸ kr)
  have cl : omegaRosterClosed V t.T :=
    t.countablyClosed h' b b' kρ (t.inaccessibleExact h' b b' kρ hℓ)
  have ans := z.guardedLift t.step tr t.after ax qx (tr _ qx _ in₀) (tr _ qx _ y) pr₀
    lg v' g' a u e (μ:=μ) (by rwa [← t₀.acts _ in₀]) high.2.1 high.1.1 cl seq
  rwa [← t₀.target,← t₀.acts _ y] at ans

end IU13B2.Dyadic.InternalTree.Loom
