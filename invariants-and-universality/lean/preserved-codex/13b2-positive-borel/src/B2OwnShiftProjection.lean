import B2OwnShiftLevel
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



theorem delayedTree.projection (h : delayedTree V ξ X Y) (d : DropBit V x z) :
    ordinalProjection V ξ Y x y ↔ ordinalProjection V ξ X y z := by
  constructor
  · rintro ⟨H,m,s⟩
    refine ⟨H,m,fun k wk => ?_⟩
    have w := V.laws.infinity.1.2 _ wk
    obtain ⟨f,_,p,v⟩ := s _ w
    rcases ((h.level d w).mp v).2 with e|⟨i,g,t,s',l,r,o⟩
    · exact (V.laws.empty_spec _ (e ▸ at_top V k)).elim
    obtain rfl := V.succ_inj wk (V.omega_ord.1 _ w _ t) s'
    exact ⟨g,l,fun _ u => p _ (r _ u),o⟩
  rintro ⟨H,m,s⟩
  refine ⟨H,m,fun n w => ?_⟩
  obtain ⟨f,l,p⟩ := restrict_map m (V.omega_ord.1 _ w)
  refine ⟨f,l,p,(h.level d w).mpr ⟨l,?_⟩⟩
  rcases omega_split w with e|⟨k,wk,rfl⟩
  · exact .inl e
  obtain ⟨g,r,q,v⟩ := s k wk
  exact .inr ⟨k,g,at_top _ _,rfl,r,delayAt.inside r l m q p
    (fun _ u => (V.mem_succ _ _).mpr (.inl u)),v⟩

theorem delayedTree.atLevel (h : delayedTree V ξ X Y) (d : DropBit V x z)
    (w : V.mem n V.omega) :
    V.mem f (V.app (sectionLevels V Y x y) n) ↔ delayAt V ξ X y z n f :=
  ((sectionLevels.read _ _ _ _).2 _ w _).trans (h.level d w)

end IU13B2.Dyadic.InternalTree.Loom
