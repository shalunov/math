import B2ShiftSection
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

theorem descentBook.section (h : descentBook G a₀ X ξ τ W A j B K L Q)
    (l : Inaccessible V δ) (m : V.obj) :
    V.sub Q (V.app a₀.H δ) ∧ ∃ U, V.sub U (V.app a₀.H δ) ∧
      ∀ r, V.atPair Q m r ↔ V.mem r U := by
  obtain ⟨U,c⟩ := V.cut (V.app a₀.H δ) (push Q (V.env m))
    (fun s => V.atPair (s 1) (s 2) (s 0)) (by sets16410)
  refine ⟨?_,U,fun _ a => ((c _).mp a).1,?_⟩
  · intro y b
    obtain ⟨u,v,g,w,rfl⟩ := h.rule.1 _ b
    exact rank_limit_closed_ordered a₀.levelsOk l.1.1 (inaccessible_no_last_rank l) g w
  intro r
  refine ⟨fun p => (c _).mpr ⟨?_,p⟩,fun q => ((c _).mp q).2⟩
  obtain ⟨_,_,_,v,e⟩ := h.rule.1 _ p
  exact (ordered_inj e).2.symm ▸ v

/-- Relate a marked old bank to the moved *actual* legality graph.
    Only the old section strictly below the old critical point is tested. -/
theorem descentBook.shift (h : descentBook G a₀ X ξ τ W A j B K L Q)
    (g : NominalIssuer V δ a₀.H Z κ ℓ θ F R Y j')
    (bound : V.sub Z (V.app a₀.H δ)) (small : V.sub P (V.app a₀.H δ))
    (t : V.mem i κ) (mark : ∀ x, V.atPair Z i x ↔ V.mem x P)
    (y : V.mem m (V.app a₀.H δ))
    (o : ∀ ν x, V.mem ν κ → V.atPair P ν x → V.atPair Q m (V.ordered ν x))
    (w : V.mem μ ℓ) (q : V.mem (V.ordered μ N) (V.app a₀.H ℓ)) (r : V.atPair P μ N) :
    V.atPair (V.app j' Q) (V.app j' m) (V.ordered μ N) := by
  obtain ⟨u,U,a,b⟩ := h.section g.h m
  obtain ⟨_,kx,k,c₀⟩ := issuer_bounded g bound
  have tr := g.r.trans g.θo (at_top _ _)
  have p := (issuer_tagged g bound small t mark q).mp r
  have e := issuer_under_top g small
  have v := g.ty _ (g.el.1.2 _ e).1 _ p
  have n := g.ty _ (g.ty _ v _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))) _
    ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  refine (section_image g.el tr g.ty (issuer_under_top g u) (issuer_below g _ y)
    (issuer_under_top g a) b _ v).mpr ?_
  exact sectionBelow.move g.el tr g.ty e kx (issuer_under_top g a)
    (fun _ _ d f => (b _).mp (o _ _ d f)) (g.ty _ (g.el.1.2 _ kx).1 _ (k _ w)) n (k _ w) p

end IU13B2.Dyadic.InternalTree.Loom
