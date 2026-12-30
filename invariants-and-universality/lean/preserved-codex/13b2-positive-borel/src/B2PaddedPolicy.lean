import B2PaddedShort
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


theorem localMove.box (r : localMove V δ W H κ ℓ θ R Y j (V.app W σ))
    (h : Inaccessible V σ) (s : V.mem σ δ) (b : V.mem χ σ) (k : V.mem κ χ)
    (z : Inaccessible V ℓ) (q : V.sub Q (V.app W δ)) :
    ∃ B, V.mem B (V.app W σ) ∧ boxRestriction V Q (V.app W χ) B ∧ V.sub B Q ∧
      ∀ m x, V.mem m (V.app W χ) → V.mem x (V.app W ℓ) →
        (V.atPair (V.app r.f B) (V.app r.f m) x ↔ V.atPair (V.app j Q) (V.app j m) x) := by
  have a := r.issuer
  have o := a.h.1.1
  have d := o.1 _ s _ b
  obtain ⟨U,v⟩ := a.v.restrict o s
  have u := a.v.agree v o (below_top s) (at_top _ _)
  have m : V.mem (V.app W χ) (V.app W σ) := by
    rw [u,a.v.agree v o (below_top s) (below_top b)]
    exact column_level v b
  obtain ⟨B,y,p,t⟩ := boxRestriction.make h v (u ▸ m) Q
  rw [← u] at y
  have g := issuer_below a _ a.ax
  have x := a.r.trans a.θo (at_top _ _)
  have w := p.shift a.el x a.ty (issuer_under_top a q) (x _ g _ m) (x _ g _ y)
  refine ⟨_,y,p,t,?_⟩
  intro n f i l
  exact (r.innerTest v h u (h.1.1.1 _ b _ k) z y (r.before _ m _ i) l).trans
    (w _ _ ((a.el.mem_iff (x _ (x _ g _ m) _ i) (x _ g _ m)).mpr i) (r.hitRank k d _ l))

theorem shiftMount.shortLegality
    {t : localMove V δ a₀.H Z κ ℓ θ R Y j (V.app a₀.H σ)}
    (b : shiftMount a₀ Q m κ μ N Z θ (V.app a₀.H σ) ℓ R Y j F t)
    (h : Inaccessible V σ) (s : V.mem σ δ) (v : V.mem χ σ) (k : V.mem κ χ)
    (z : Inaccessible V ℓ) (q : V.sub Q (V.app a₀.H δ)) (u : V.mem m (V.app a₀.H χ)) :
    ∃ B, V.mem B (V.app a₀.H σ) ∧ boxRestriction V Q (V.app a₀.H χ) B ∧ V.sub B Q ∧
      ¬V.atPair B m (V.ordered μ N) ∧
      V.atPair (V.app t.f B) (V.app t.f m) (V.ordered μ N) := by
  obtain ⟨B,y,p,x,a⟩ := t.box h s v k z q
  exact ⟨B,y,p,x,fun e => b.absent (x _ e),(a _ _ u b.code).mpr b.present⟩

end IU13B2.Dyadic.InternalTree.Loom
