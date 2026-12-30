import B2RowCodeBounds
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

variable {C EL ER ML MR Fl Fr Bdy o : V.obj}

/-- Only the genuine code/assignment cells are supplied to the upper
    ticket. Irrelevant material in an arbitrary reply is left untouched. -/
theorem rowLimit.parameters (v : rowLimit V κ W) (G : SharpEMDecoder V)
    (n : V.mem ν κ) (N : V.obj) :
    ∃ E R z, V.Map z V.omega (V.app W κ) ∧ rowParams G ν E R z ∧
      (∀ x, V.mem x E ↔ V.Map x V.omega (V.app W ν)) ∧
      (∀ c x, V.mem c G.C → V.mem x E → (V.atPair N c x ↔ V.atPair R c x)) := by
  obtain ⟨E,_,_,_,_,_,_,p⟩ := sharp_actual_em_literal_frame_rows G (V.app W ν) V.empty
  have w := v.levelsOk.ordinals v.ord (at_top _ _) _ v.infinite
  have t := v.levelsOk.trans v.ord (at_top _ _) _ w _ V.laws.infinity.1.1
  have c := v.codes G
  have e := v.env (column_level v.levelsOk n) (fun _ h => (p.env _).mp h)
  obtain ⟨R,r⟩ := V.relate G.C E (V.env N) (fun s => V.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change V.Rel G.C E R (V.atPair N) at r
  obtain ⟨_,_,l₁,l₂,l₃,l₄,_,l₅,l₆,l₇⟩ := G.literal
  obtain ⟨z,m,k⟩ := rowParams.make (G := G) w t c
    (v.rel c w l₁) (v.rel c w l₂) (v.rel c w l₃) (v.rel c w l₄)
    (v.rel c c l₅) (v.rel c c l₆) (v.rel c c l₇)
    (v.levelsOk.ordinals v.ord (at_top _ _) _ n) e (v.rel c e r)
  exact ⟨E,R,z,m,k,p.env,fun _ _ h y => (r.2 _ _ h y).symm⟩


end IU13B2.Dyadic.InternalTree.Loom
