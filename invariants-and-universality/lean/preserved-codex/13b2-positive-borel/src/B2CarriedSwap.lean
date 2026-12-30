import B2CarriedAcross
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


theorem carriedCell.cross
    (v : carriedCell V T (readKit G) ν N χ z) (p : sharedRank V T B w)
    (s : stageTower V B) (a : segmentTower V T V.omega) (b : segmentTower V B V.omega)
    (o : V.Ordinal w) (x : V.mem w T) (y : V.mem w B)
    (e : widthGuard V T V.omega w) (g : widthGuard V B V.omega w)
    (r : V.isTrans T) (t : V.isTrans B) (q : V.mem χ w) :
    carriedCell V B (readKit G) ν N χ z ∧ V.mem N B := by
  obtain ⟨n,m,u,A,v₁,l,C,v₂,k,d,z₀⟩ := v
  have a₁ := p.matchLevel s a b o x y e g r t (o.1 _ q _ n) v₁ l
  have b₁ := p.matchLevel s a b o x y e g r t q v₂ k
  exact ⟨⟨n,m,u,A,a₁.1,a₁.2,C,b₁.1,b₁.2,d,z₀⟩,t _ b₁.1 _ d⟩

theorem cutStep.carried {R₀ : V.obj → Prop}
    (v : carriedCell V T (readKit G) ν N χ z) (p : cutStep V X T B j w R₀)
    (s : stageTower V X) (a : segmentTower V T V.omega) (b : segmentTower V X V.omega)
    (r : V.isTrans T) (q : V.mem χ w) (high : Inaccessible V w) (om : V.mem V.omega X) :
    carriedCell V B (readKit G) ν N χ z ∧ V.mem N B := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,C,c,_,_,_,_,_,_,_,_,_,_,_,u,_,_,e,
    d,l,m,k⟩ := p
  have g := (stageTower.shift c.arrow c.trans c.target om).mp s
  have h := (segmentTower.shift c.arrow c.trans c.target om).mp b
  have w₁ : V.mem w B := by
    have y := (c.arrow.1.2 _ c.owns.crit).1
    rcases ord_trichotomy_native high.1.1 (c.arrow.map_ordinal c.target c.owns.crit
      (ord_mem high.1.1 c.owns.less)) with eq|lt|gt
    · rwa [eq]
    · exact c.target _ y _ lt
    exact (not_self (c.jump _ gt)).elim
  exact v.cross ⟨C,d,m,l,k⟩ g a h high.1.1 u w₁ e (widthGuard.down high _) r c.target q

end IU13B2.Dyadic.InternalTree.Loom
