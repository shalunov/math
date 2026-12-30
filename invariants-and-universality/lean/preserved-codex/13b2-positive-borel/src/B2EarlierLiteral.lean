import B2EarlierIssue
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


theorem earlierWidths.literal (u : earlierWidths V δ κ F)
    (l : Inaccessible V δ) (v : levels V δ W) (o : V.Ordinal θ) (t : V.mem δ θ)
    (a : Inaccessible V η) (w : V.mem η δ) (k₀ : V.mem κ ν) (s : V.mem ν η)
    (r : localMove V δ W Z κ ℓ θ R Y j (V.app W η))
    (late : V.mem μ ℓ) (hit : V.mem μ (V.app j F)) :
    V.mem μ (V.app r.f F) ∧ ∃ I K Z P E D, subtreeOwner V r.T μ (V.app r.f ν) I K Z P E D := by
  obtain ⟨U,b⟩ := v.restrict l.1.1 w
  have eq := v.agree b l.1.1 (below_top w) (at_top _ _)
  have base : chartBase V (V.app W η) := eq.symm ▸ chartBase.rank a b
  have ad := v.ordinals l.1.1 (below_top w)
  have y := ad _ (a.1.1.1 _ s _ k₀)
  have p : V.mem F (V.app W η) := by
    rw [eq] at y ⊢
    exact rank_subset_mem b y (fun x h => ((u x).mp h).1)
  have h := ((r.jumps y).2.2.2 _ p _ late).mpr hit
  have q : relativeTicket V (fun X s => ∀ k, V.mem k (s 0) → earlierOffer V X (s 1) k (s 2)) := by
    apply relativeTicket.inside
    apply earlierOffer.ticket
  have z : ∀ k, V.mem k (V.app r.f F) →
      earlierOffer V r.T (V.app r.f V.omega) k (V.app r.f ν) :=
    ((innerEmbedding.ofFull r.step r.before r.after).read q (push F (push V.omega (V.env ν)))
      (by rintro (_|_|n); exact p; exact base.omega; exact ad _ s)).mp (u.tables l v o t a w k₀ s)
  rw [(actual_selected_omega_fixed r.step r.before r.after base.omega).1] at z
  have step := (r.step.mem_iff y (ad _ s)).mpr k₀
  have lt := (r.step.map_ordinal r.after (ad _ s) (ord_mem a.1.1 s)).1 _ step _ ((r.jumps y).2.1 _ late)
  exact ⟨h,(z _ h).get (base.lists r.before r.after r.step) (r.step.1.2 _ (ad _ s)).1 lt⟩

end IU13B2.Dyadic.InternalTree.Loom
