import B2CarriedCell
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


theorem carriedCell.read
    (p : carriedCell V D (readKit G) ν N χ z)
    (l : Inaccessible V δ) (s : levels V δ H) (d : V.mem χ δ)
    (u : V.sub (V.app H δ) D) (t : V.isTrans D) :
    V.mem ν χ ∧ V.mem N (V.app H χ) ∧ V.Map z V.omega (V.app H χ) ∧
      ∃ J, rowParams G ν J N z ∧ ∀ x, V.mem x J ↔ V.Map x V.omega (V.app H ν) := by
  obtain ⟨k,o,next,A,_,a,C,_,c,n,m,J,y,g,e⟩ := p
  have b := s.mono l.1.1 (at_top _ _) d
  have q := l.1.1.1 _ d _ k
  obtain rfl := a.agrees t (fun _ w => u _ (s.mono l.1.1 (at_top _ _) q _ w)) s l.1.1 q
  obtain rfl := c.agrees t (fun _ w => u _ (b _ w)) s l.1.1 d
  obtain ⟨L,v⟩ := s.restrict l.1.1 d
  have r : rowLimit V χ L := by
    refine ⟨ord_mem l.1.1 d,v,o,?_⟩
    intro i ix
    obtain ⟨_,h,rfl⟩ := next _ ix
    exact h
  have b₀ := s.agree v l.1.1 (below_top d) (at_top _ _)
  have a₀ := s.agree v l.1.1 (below_top d) (below_top k)
  obtain ⟨P,u₀⟩ := V.cartesian V.omega (V.app H ν)
  have i : V.mem P (V.app H χ) := by
    rw [b₀]
    exact r.product (v.ordinals r.ord (at_top _ _) _ r.infinite) (a₀.symm ▸ column_level v k) u₀
  refine ⟨k,n,m,J,g,fun x => ⟨fun w => (e x (s.trans l.1.1 (below_top d) _ y _ w)).mp w,?_⟩⟩
  intro hx
  have r₁ : V.mem x (V.app H χ) := by
    rw [b₀] at i ⊢
    exact rank_subset_mem v i ((V.laws.power_spec _ _).mp (column_map u₀ hx))
  exact (e _ r₁).mpr hx

end IU13B2.Dyadic.InternalTree.Loom
