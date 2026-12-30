import B2TransferRowSelect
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


theorem ampleCarrier.cells (h : ampleCarrier V δ W X) (t : V.isTrans X) (D : V.obj) :
    cellScheme V X δ D := by
  intro η _ e A _ a P _ p f _
  have r := h.base
  have o := h.large.1.1
  have eq := a.agrees t (fun _ b => h.contains _ (r.mono o (at_top _ _) e _ b)) r o e
  rw [eq] at p
  obtain ⟨B,b⟩ := V.cut P (push X (push f (V.env D)))
    (fun s => ∃ z, V.mem z (s 1) ∧ V.atPair (s 2) (s 0) z ∧ extendsOne V (s 3) z)
      (by unfold extendsOne Sets.sub; int16410)
  have sub : V.sub B P := fun _ u => ((b _).mp u).1
  exact ⟨B,h.contains _ (rank_subset_mem r (r.mono o (at_top _ _) e _ p) sub),
    sub,fun _ _ => b _⟩

theorem upperPath.cell {C : V.obj}
    (p : upperPath V D X i δ W) (nw : V.mem n V.omega)
    (a : codes V n D R) (b : codes V n X U) (v : pairedRelation V n D X R U C E)
    (e : V.mem η δ) (u : V.mem A X) (t : stageLevel V X η A)
    (l : V.mem P A) (fx : V.mem f X) (m : V.Map f P U)
    (c : chartLists V X) :
    ∃ B, V.mem B X ∧ V.sub B P ∧ ∀ x, V.mem x P → (V.mem x B ↔ V.mem (V.app f x) E) := by
  have z := p.source _ p.height _ p.root.large.2.1
  have d : V.mem δ X := p.fixed ▸ (p.arrow.1.2 _ p.height).1
  have q := v.select a b p.source p.target (p.source _ z) (p.target _ c.omega) nw
  have r : cellScheme V X (V.app i δ) E := (q.move p.arrow nw p.height).mp
    (p.root.cells p.source C)
  rw [p.fixed] at r
  have px := p.target _ u _ l
  obtain ⟨B,s,y,h⟩ := r _ (p.target _ d _ e) e _ u t _ px l _ fx
  refine ⟨_,s,y,fun x k => ?_⟩
  rw [h _ (p.target _ px _ k),and_iff_right k,
    ← extendsOne.actual b (v.bounds a b).2 (m.2 _ k).1]
  constructor
  · rintro ⟨r,_,h',t'⟩
    rwa [map_at m h']
  exact fun t' => ⟨_,c.tuple nw ((b _).mp (m.2 _ k).1),(m.2 _ k).2,t'⟩

end IU13B2.Dyadic.InternalTree.Loom
