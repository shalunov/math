import B2OwnWordAddress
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


theorem digitWord.read (p : digitWord V κ γ n z) (nw : V.mem n V.omega)
    (b : n ≠ V.empty) (d : V.mem x γ) (o : V.Ordinal κ)
    (c : ∀ y, V.mem y B ↔ V.mem y κ ∧ addressBit V κ γ V.omega V.empty D y)
    (h : indexTape V κ V.empty x n z H) :
    V.mem (V.app H n) B ↔ V.atPair D x z := by
  obtain ⟨u,e⟩ := h.map.2 n (at_top _ _)
  rw [c]
  constructor
  · rintro ⟨_,a|⟨y,m,Z,F,v,t,_,q,g,l,s⟩⟩
    · exact (not_self (a ▸ p.above nw b h e)).elim
    obtain ⟨rfl,rfl,rfl⟩ := p.equal q d v o nw t h g e l
    exact s
  intro t
  exact ⟨u,.inr ⟨_,_,_,_,d,nw,b,p,h,e,t⟩⟩

theorem markedCut.minimal (h : markedCut V B X i)
    (o : V.Ordinal i) (γo : V.Ordinal γ) (u : i ≠ V.empty)
    (x : V.mem γ X) (m : V.mem γ B)
    (b : ∀ y, V.mem y B → y = γ ∨ V.mem γ y) : V.mem γ i := by
  obtain ⟨A,Y,r,⟨F,f,q⟩,sub,t⟩ := h
  obtain ⟨j,d,_⟩ := V.laws.foundation i u
  have y := (sharp_marked_stage_ordinals o f _ q _ (ord_mem o d)).mpr d
  obtain ⟨s,vs⟩ := markedFrame.exists_table V Y A
  obtain ⟨w,vw⟩ := markedFrame.exists_table V X B
  obtain ⟨P,e,k,p⟩ := cutProgram.make V
  obtain ⟨g,z,_⟩ := constant_assignment y
  have j' := t s w vs vw _ (p.code vs 2) (p.code vw 2) g z
  have h' := (vw.2 _).mpr (sharp_em_map_widen z sub)
  by_contra no
  have a (l) (v : V.mem l A) : False := by
    obtain ⟨v,t⟩ := (r _).mp v
    exact no ((b _ v).elim (fun eq => eq ▸ t) (o.1 _ t _))
  have e' := (p.inside vs ((vs.2 _).mpr z)).mpr (fun z _ v => (a _ v).elim)
  have z' := (p.inside vw h').mp (j'.mp e') γ x m
  have tr := sharp_marked_stage_transitive (Par := A) o (A := Y) ⟨F,f,q⟩
  exact no ((sharp_marked_stage_ordinals o f _ q _ γo).mp (tr _ (z.2 _ V.laws.infinity.1.1).1 _ z'))

end IU13B2.Dyadic.InternalTree.Loom
