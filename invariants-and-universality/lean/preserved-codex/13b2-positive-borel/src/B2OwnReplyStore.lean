import B2OwnReplyStretch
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



variable {S₁ : V.obj}

theorem shiftReady.lowerStored (r : shiftReady G a₀ X τ W A f j κ N R Z)
    (save : enduringTests V δ a₀.H (V.app W τ) T (V.ordered X f) c R)
    (base : playBase G δ (V.ordered X f) τ W A)
    (row : playRow V G.C A (V.app W τ) j (V.succ j) S₁ D T)
    (l : Inaccessible V δ) (sym : lowerSymbol G c) (q₀ : lowerBendCode G q)
    (m : V.Map z V.omega (V.app a₀.H κ)) (args : bendArgs V z c) :
    V.atPair N q z := by
  obtain ⟨T',U,D',_,_,_,_,i,h,clip,mk,tw,mark,law⟩ := r
  have bend := save.bendsLower base row l sym law mk.small tw mark
  have r₀ := h.2.2.1 _ _ law.1 clip
  obtain ⟨H₁,v₁,rfl⟩ := row.localRank
  obtain ⟨H₂,v₂,rfl⟩ := h.1.localRank
  rw [v₁.agree v₂ row.height (at_top _ _) (at_top _ _)] at bend
  have e := base.rank.1 _ base.large _ (l.1.1.1 _ l.2.1 _ V.laws.infinity.1.1)
  obtain ⟨_,fr⟩ := h.1.truth
  exact (q₀.2 fr (v₂.trans h.1.height (at_top _ _))
    (h.1.contains _ (base.stages.ordinals base.rank (at_top _ _) _ e)) r₀ m args).mpr bend

theorem entryBack.withLower (h : entryBack a₀.emb ξ X xx yy ii ww n u v f)
    (l : Woodin V δ) (s : entrySymbol G b) (sym : lowerSymbol G c) (q₀ : lowerBendCode G q)
    (r : lengthRead V δ (V.app a₀.H δ) d) (base : playBase G δ (V.ordered X f) τ W A)
    (o : V.Ordinal α) (y : V.mem τ α) (pn : V.mem p V.omega) (w : a₀.ext.mem bb a₀.ext.omega) :
    ∃ e κ N, a₀.ext.mem bb e ∧ recordHit a₀ d (V.ordered p (V.ordered n v)) κ N e ∧
      freshRecord G a₀ d b X τ W A f n u v α κ N ∧
      ∀ z, V.Map z V.omega (V.app a₀.H κ) → bendArgs V z c → V.atPair N q z := by
  obtain ⟨T,U,D,_,_,_,_,row⟩ := base.minus l.1 a₀.levelsOk o y
  obtain ⟨R,test⟩ := enduringTests.make a₀.levelsOk (V.app W τ) T (V.ordered X f) c
  obtain ⟨e,κ,N,Z,t,hit,rc,ready⟩ := h.prepared l s r base o y pn w test.1
  exact ⟨e,κ,N,t,hit,rc,fun _ m a => ready.lowerStored test base row.1 l.1 sym q₀ m a⟩


end IU13B2.Dyadic.InternalTree.Loom
