import B2OwnShiftContest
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



theorem shiftedContest.blank (V : ZFCModel.{0}) : ∃ f, LeadCausal V f := by
  have v : V.mem V.empty (C V) :=
    (V.laws.power_spec _ _).mpr (fun i w => (V.laws.empty_spec _ w).elim)
  obtain ⟨f,l,r⟩ := intrinsic_seed_constant_map (D:=C V) v
  refine ⟨f,l.map,fun i _ x y u s _ => ?_⟩
  rw [map_at l.map (r _ u),map_at l.map (r _ s)]

theorem boardNode.empty (o : ordinalProjection V ξ X x y) :
    V.mem (boardNode V V.empty V.empty V.empty V.empty) X := by
  obtain ⟨_,_,q⟩ := o
  obtain ⟨f,m,_,a,b,_,_,_,s,t,rfl,rfl,rfl,h⟩ := q V.empty V.laws.infinity.1.1
  have zero (u) (p : V.sub u V.empty) : u = V.empty :=
    V.laws.ext _ _ (fun _ => ⟨p _,fun l => (V.laws.empty_spec _ l).elim⟩)
  obtain rfl := zero a (fun j k => ((s j).mp k).1)
  obtain rfl := zero b (fun j k => ((t j).mp k).1)
  have e := zero f (by
    intro i k
    obtain ⟨_,l,_⟩ := m.1 _ k
    exact (V.laws.empty_spec _ l).elim)
  exact e ▸ h

theorem shiftedContest.root (u : shiftedContest a₀ ξ X) :
    V.mem (boardNode V V.empty V.empty V.empty V.empty) X := by
  obtain ⟨f,g⟩ := shiftedContest.blank a₀.ext
  obtain ⟨_,_,p⟩ := u.lead _ g
  apply (boardNode.lift a₀.emb).mp
  rw [a₀.emb.zero]
  exact boardNode.empty p

theorem shiftedContest.noChallenge (u : shiftedContest a₀ ξ X)
    (h : challengeData a₀.ext (a₀.emb.j (V.app a₀.H δ)) a₀.F (a₀.emb.j ξ)
      (sectionLevels a₀.ext (a₀.emb.j X))) : False := by
  obtain ⟨f,p,v⟩ := h.lead a₀.table
  obtain ⟨y,r,s⟩ := u.lead _ p
  exact v _ r (sectionLevels.passes.mpr s)

end IU13B2.Dyadic.InternalTree.Loom
