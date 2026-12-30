import B2OwnAlgebraConstants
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


structure smallWords (V : ZFCModel.{0}) (κ H γ A D : V.obj) (ops : List V.obj) : Prop where
  small : IU13B1.Large.Small V κ A
  index : wordIndexed V κ (V.app H κ) A
  constants : containsConstants V κ (V.app H κ) (V.app H γ) A
  rows : containsRows V κ (V.app H κ) A
  sep : distinguishes V D
  action : actsOnWords V κ (V.app H κ) A D
  more : ∀ R ∈ ops, actsOnWords V κ (V.app H κ) A R

theorem omegaOneGood.algebra (p : omegaOneGood V κ) (h : Inaccessible V κ)
    (v : levels V κ H) (u : V.mem γ κ) (t : V.Product (V.app H κ) (V.app H κ) P)
    (ops : List V.obj) (run : ∀ R ∈ ops, V.Map R P (V.app H κ)) :
    ∃ A D, smallWords V κ H γ A D ops := by
  obtain ⟨D,m,y⟩ := distinguishes.make (v.trans h.1.1 (at_top _ _)) t
  obtain ⟨K,k⟩ := V.cartesian V.omega V.omega
  obtain ⟨i,a,b,c,d,e⟩ := p.parametersAbove h v k u
  obtain ⟨I,r⟩ := V.cartesian V.omega κ
  obtain ⟨Q,q⟩ := V.cartesian (V.power I) (V.app H κ)
  obtain ⟨R,l⟩ := graphBank.thin r q k
  obtain ⟨E,j⟩ := graphBank.rows h v r q
  obtain ⟨F,f⟩ := graphBank.constants r q (v.mono h.1.1 (at_top _ _) u)
  obtain ⟨params,w⟩ := graphBank.actions r q t (D :: ops) (by
    intro z h'
    rcases List.mem_cons.mp h' with rfl|h'
    · exact m
    exact run z h')
  obtain ⟨B,x,z,g,closed⟩ := parameterHull.build c d (R :: E :: F :: params)
  obtain ⟨A,s⟩ := graphBank.make V B Q
  have act := w _ _ s g (fun _ h => closed _ (by simp [h]))
  obtain ⟨β,β₀,β₁⟩ := rank_level_small h v a
  have sm := V.trans (sub_bound (show V.sub A B from fun _ h => ((s _).mp h).1)) (V.trans z β₁)
  exact ⟨A,D,⟨β,β₀,sm⟩,l _ _ s g (fun _ h => x _ (e _ h)) (closed _ (by simp)),
    f _ _ s (fun _ h' => x _ (v.mono h.1.1 (below_top a) b _ h')) (closed _ (by simp)),
    j _ _ s (fun _ h => x _ (d _ h)) (closed _ (by simp)),y,
    act _ (by simp),fun _ h => act _ (List.mem_cons_of_mem _ h)⟩

end IU13B2.Dyadic.InternalTree.Loom
