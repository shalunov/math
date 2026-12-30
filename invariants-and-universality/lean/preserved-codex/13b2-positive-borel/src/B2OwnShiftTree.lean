import B2OwnShiftProjection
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



theorem delayedTree.levels (h : delayedTree V ξ X Y)
    (c : ∀ x y, levelTree V ξ (sectionLevels V X x y)) (x y : V.obj) :
    levelTree V ξ (sectionLevels V Y x y) := by
  obtain ⟨z,d⟩ := DropBit.anyInput V x
  refine ⟨fun _ w _ p => ((h.atLevel d w).mp p).1,?_⟩
  rintro n f ⟨w,p,m⟩ i q
  have wi := V.omega_ord.1 _ w _ q
  obtain ⟨v,l,r⟩ := restrict_map m ((ord_mem V.omega_ord w).1 _ q)
  refine ⟨v,(h.atLevel d wi).mpr ⟨l,?_⟩,r⟩
  rcases omega_split wi with e|⟨j,wj,rfl⟩
  · exact .inl e
  rcases ((h.atLevel d w).mp p).2 with e|⟨k,g,t,rfl,a,b,s⟩
  · exact (V.laws.empty_spec _ (e ▸ q)).elim
  have wk := V.omega_ord.1 _ w _ t
  have jk : V.mem j k := by
    rcases (V.mem_succ _ _).mp q with o|o
    · exact (ord_mem V.omega_ord wk).1 _ o _ (at_top _ _)
    exact o ▸ at_top V j
  obtain ⟨u,e,p'⟩ := (c y z).2 k g ⟨wk,((sectionLevels.read _ _ _ _).2 _ wk _).mpr s,a⟩ j jk
  have m' := (c y z).1 _ wj _ e
  exact .inr ⟨j,u,at_top _ _,rfl,m',delayAt.inside m' l m (fun _ o => b _ (p' _ o)) r
    (fun _ o => (V.mem_succ _ _).mpr (.inl o)),((sectionLevels.read _ _ _ _).2 _ wj _).mp e⟩

end IU13B2.Dyadic.InternalTree.Loom
