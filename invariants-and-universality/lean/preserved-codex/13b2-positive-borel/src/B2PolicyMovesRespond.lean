import B2PolicyMovesTransfer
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
theorem rootedAction.respond
    (act : rootedAction r₀' X T i) (r : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M₀ g₀ r₀')
    (l : Woodin V δ) (u : ampleCarrier V δ a₀.H X) (s : stageTower V X)
    (st : segmentTower V X V.omega) (z : Inaccessible V ℓ)
    (h : V.mem δ X) (b : V.mem ℓ w) (wd : V.mem w (V.app i δ))
    (g : widthGuard V T V.omega w) :
    ∃ D : returnData V, ∃ B i' L' p', D.edge X (V.app a₀.H η) μ w B i' L' p' ∧
      cutStep V X T B i' w (fun x => V.mem x ℓ) := by
  rw [act.fixesWoodin r l u s z h] at wd
  have v := a₀.levelsOk
  have o := l.1.1.1
  obtain ⟨χ,k,cd,a,_⟩ := a₀.highCover l wd
  obtain ⟨σ,cs,sd,p,_⟩ := a₀.highCover l cd
  have ls := p.1.1.1 _ cs _ (a.1.1.1 _ k _ b)
  have n := p.1.1.1 _ ls _ r.beyond
  have x : V.mem (V.app a₀.H η) (V.app a₀.H σ) :=
    (v.2 _ (below_top sd) _).mpr ⟨_,n,fun _ h => h⟩
  obtain ⟨t,cut⟩ := r₀'.enlarge x (column_level v sd) (v.trans o (below_top sd))
  have kc := a.1.1.1 _ (a.1.1.1 _ k _ b) _ r₀'.issuer.kell
  have inc := t.step.ordinal_sub_image t.before t.after (v.ordinals o (below_top sd) _ cs) a.1.1
  have seed := act.guardedDirectory r l u s z cut p sd kc cs ls _ (inc _ k)
    ((ord_mem o wd).1 _ b _ r.mounted.late) g
  exact act.transfer r l u s st z cut p sd ls (p.1.1.1 _ cs _ k) g seed

end IU13B2.Dyadic.InternalTree.Loom
