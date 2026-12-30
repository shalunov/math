import B2OwnPackingProgram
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

theorem padded_at_rank (e k : (W₁).obj) :
    sharpEMPadded W₁ e k ↔ sharpEMPadded V e.val k.val := by
  let w := (W₁).omega
  let get (x : V.obj) (a : V.mem x V.omega) : (W₁).obj := ⟨x,sharp_actual_rank_member h v w a⟩
  have tr := v.trans h.1.1 (at_top _ _)
  constructor
  · rintro ⟨b,bw,a,l⟩
    refine ⟨b.val,bw,?_,fun i m => l (get i m) m⟩
    rintro t i j ⟨q,s,d⟩
    obtain ⟨p,u⟩ := sharp_actual_rank_ordered_components h v (tr _ e.property _ s)
    obtain ⟨x,y⟩ := sharp_actual_rank_ordered_components h v (tr _ u _ d)
    exact a ⟨t,p⟩ ⟨i,x⟩ ⟨j,y⟩ ⟨⟨q,u⟩,s,d⟩
  rintro ⟨b,bw,a,l⟩
  refine ⟨get b bw,bw,?_,fun i m => l i.val m⟩
  intro t i j s
  exact a t.val i.val j.val ((sharp_actual_rank_tag_read h v e t i j).mp s)

theorem padded_stock_rank (P C : (W₁).obj) (c : sharpEMPaddedCodes W₁ P C) :
    sharpEMPaddedCodes V P.val C.val := by
  have tr := v.trans h.1.1 (at_top _ _)
  intro z
  constructor
  · intro f
    obtain ⟨e,k,i,me,mk,wi,q,a,b,p⟩ := (c ⟨z,tr _ C.property _ f⟩).mp f
    exact ⟨e.val,k.val,i.val,(RankSets.map_iff h v e _ _).mp me,
      (RankSets.map_iff h v k _ _).mp mk,wi,congrArg Subtype.val q,
      (sharp_actual_rank_parser_decrease h v _ e k).mp a,
      (sharp_actual_rank_code_grammar h v _ _ e).mp b,(padded_at_rank h v e k).mp p⟩
  rintro ⟨e,k,i,me,mk,wi,rfl,a,b,p⟩
  let w := (W₁).omega
  let E := (W₁).power P
  let e' : (W₁).obj := ⟨e,rank_map_mem h v w.property E.property me⟩
  let k' : (W₁).obj := ⟨k,rank_map_mem h v w.property w.property mk⟩
  let i' : (W₁).obj := ⟨i,tr _ w.property _ wi⟩
  exact (c ((W₁).ordered ((W₁).ordered e' k') i')).mpr
    ⟨e',k',i',(RankSets.map_iff h v e' w E).mpr me,(RankSets.map_iff h v k' w w).mpr mk,wi,rfl,
      (sharp_actual_rank_parser_decrease h v _ e' k').mpr a,
      (sharp_actual_rank_code_grammar h v _ _ e').mpr b,(padded_at_rank h v e' k').mpr p⟩

end IU13B2.Dyadic.InternalTree.Loom
