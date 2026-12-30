import B2OwnMenuSection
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



theorem oddWord.readSection (p : storedCut V D B i δ H κ ρ) (s : Inaccessible V κ)
    (xd : V.mem X D) (ld : V.mem (V.app (sectionLevels V X x y) n) D) (nw : V.mem n V.omega)
    (ux : takeBits V x n u) (vy : takeBits V y n v)
    (word : oddWord V B (V.app i X) ξ K j m n u v f) :
    V.mem f (V.app i (V.app (sectionLevels V X x y) n)) := by
  have a := p.path
  have o := a.root.large.1.1
  have kd := o.1 _ p.small _ p.below
  obtain ⟨R,r⟩ := a.root.base.restrict o kd
  have top := a.root.base.agree r o (below_top kd) (at_top _ _)
  have sub := a.source _ (a.root.contains _ (column_level a.root.base kd))
  have fix := p.low s
  rw [top] at fix sub
  have hn := r.trans s.1.1 (at_top _ _) _ (rank_omega_mem s r) _ nw
  have hu := rank_subset_mem r hn (show V.sub u n from fun _ q => ((ux _).mp q).1)
  have hv := rank_subset_mem r hn (show V.sub v n from fun _ q => ((vy _).mp q).1)
  have law : localContainsTagged V D X n u v (V.app (sectionLevels V X x y) n) := by
    rintro _ h _ _ _ _ g _ rfl rfl rfl
    exact ((sectionLevels.read V X x y).2 _ nw _).mpr ⟨u,v,_,_,_,ux,vy,rfl,rfl,rfl,h⟩
  have moved := law.shift a.source a.target a.arrow xd ld (sub _ hn) (sub _ hu) (sub _ hv)
  rw [fix _ hn,fix _ hu,fix _ hv] at moved
  exact moved _ word.2.2.1 _ _ _ rfl rfl rfl

end IU13B2.Dyadic.InternalTree.Loom
