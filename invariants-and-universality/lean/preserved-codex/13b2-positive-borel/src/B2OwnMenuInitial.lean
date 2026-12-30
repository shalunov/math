import B2OwnMenuTrack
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


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {MM : a₀.ext.obj}

theorem menuTrack.initial (t : menuTrack a₀ S₁ S₂ d Q xx yy RR PP II JJ MM)
    (h : letterMenu G a₀ c q Z₀ ρ K L j S₁ S₂)
    (b₀ : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (s : tableState a₀ ξ B j K L yy II JJ KK LL)
    (w : wordAt a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy) a₀.ext.empty ww) :
    ∃ α, a₀.ext.mem α (a₀.emb.j (V.succ j)) ∧
      a₀.ext.atPair KK (a₀.ext.ordered ww (a₀.ext.app a₀.F (a₀.ext.app II a₀.ext.empty))) α := by
  have z₁ := a₀.ext.laws.infinity.1.1
  obtain ⟨_,_,_,_,_,_,_,op⟩ := (t.atIndex z₁).1
  have key : a₀.ext.mem (a₀.ext.app MM a₀.ext.empty) (a₀.emb.j S₁) := by
    rcases op with g|⟨_,_,_,_,v,_⟩
    · exact g.1
    exact (a₀.ext.laws.empty_spec _ v).elim
  obtain ⟨m,a,e⟩ := (a₀.emb.members _ _).mp key
  obtain ⟨κ,N,tag,_,_,_,k⟩ := startEntry.test.mp ((h.first _).mp a).2
  obtain ⟨ff,mm,o,_⟩ := (b₀.upper _ _ _).mp k
  have b := (a₀.emb.mem _ _).mpr o
  have z := w.2.2
  rw [rootWord.empty w,←a₀.emb.zero] at z
  refine ⟨_,b,(s.up _ _ _).mpr ?_⟩
  rw [rootWord.empty w,←t.chosen _ z₁,←e,←a₀.emb.zero]
  refine ⟨(a₀.emb.mem _ _).mpr ff,(a₀.emb.mem _ _).mpr mm,b,?_,
    _,_,_,_,_,(moveTag.lift a₀.emb).mpr tag,z,?_⟩
  · rw [←a₀.emb.ordered,columnInclusion]
    exact k
  rw [a₀.emb.zero]
  exact fun _ => ⟨fun u => (a₀.ext.laws.empty_spec _ u).elim,And.left⟩

end IU13B2.Dyadic.InternalTree.Loom
