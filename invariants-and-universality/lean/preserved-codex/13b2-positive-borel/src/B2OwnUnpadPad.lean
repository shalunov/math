import B2OwnInspectHorizontal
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


theorem inspection.pad (r : inspection V κ H γ β B X Y K J U N Z F T π L A s t) (i₀ : V.mem i κ)
    (l : relativeLast V (sharpMarkedDefBase V B) (shiftPoint V π L i) W)
    (h : V.Map a V.omega W) (w : V.mem m V.omega) :
    ∃ b, V.mem b Y ∧ V.Map b V.omega W ∧ paddedMap V m b ∧ sharpAssignmentAgree V m a b := by
  obtain ⟨e,_,u⟩ := r.site i₀ l
  obtain ⟨_,p⟩ := V.relate V.omega W (push m (push a (V.env V.empty)))
    (fun s => (V.mem (s 0) (s 2) → V.atPair (s 3) (s 0) (s 1)) ∧
      (¬V.mem (s 0) (s 2) → s 1 = s 4)) (by sets16410)
  change V.Rel V.omega W _ (fun i x => (V.mem i m → V.atPair a i x) ∧
    (¬V.mem i m → x = V.empty)) at p
  obtain ⟨b,d,t⟩ := select p (by
    intro k j
    rcases Classical.em (V.mem k m) with l|l
    · exact ⟨_,(h.2 _ j).1,fun _ => (h.2 _ j).2,fun v => (v l).elim⟩
    exact ⟨_,e,fun v => (l v).elim,fun _ => rfl⟩)
  have y := r.new.domain
  have z := sharp_actual_em_hull_padded_map y.cl (y.tr _ y.omega) w d
    (fun _ k => u _ (d.2 _ k).1) (fun _ k l => (t _ k).2 l ▸ (d.2 _ k).2)
  refine ⟨b,z,d,fun _ k => (t _ k).2,?_⟩
  intro k x j
  have kw := V.omega_ord.1 _ w _ j
  have g := (t _ kw).1 j
  exact ⟨fun s => ((map_at h g).symm.trans (map_at h s)) ▸ (d.2 _ kw).2,
    fun s => map_at d s ▸ g⟩

end IU13B2.Dyadic.InternalTree.Loom
