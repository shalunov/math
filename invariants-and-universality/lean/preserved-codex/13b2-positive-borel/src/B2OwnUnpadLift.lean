import B2OwnUnpadTuples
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


variable (h : Inaccessible V κ) (v : levels V κ H)
local notation "W₁" => rankModel h v

theorem rank_ticket_upper {A U C E S : (W₁).obj} (c : sharpEMTicketFrame W₁ A U C E S) :
    sharpEMTicketFrame V A.val U.val C.val E.val S.val := by
  obtain ⟨T,P,d,f,rfl,rfl,rfl⟩ := c
  have b : markedFrame W₁ T := ⟨⟨P,d⟩,f⟩
  obtain ⟨R,⟨⟨Q,s⟩,a⟩,i,j,k⟩ := upper_frame_truth h v b
  exact ⟨R,Q,s,a,i.symm,j.symm,k.symm⟩

theorem rank_later_upper {U i n f j : (W₁).obj}
    (p : sharpEMFrameLater W₁ U (fun x => V.mem x.val I ∧ (W₁).mem x j) i n f) :
    sharpEMFrameLater V U.val (fun x => V.mem x I ∧ V.mem x j.val) i.val n.val f.val := by
  have a := upper_later_tuple h v p
  refine ⟨(RankSets.map_iff h v _ _ _).mp p.1,fun k e =>
    ⟨⟨(a.1.2 _ e).1,?_⟩,a.2.1 _ e⟩,a.2.2⟩
  let z : (W₁).obj := ⟨k,sharp_actual_rank_member h v n e⟩
  rw [←rank_apply h v (x := z) p.1 e]
  exact (p.2.1 z e).1.2

end IU13B2.Dyadic.InternalTree.Loom
