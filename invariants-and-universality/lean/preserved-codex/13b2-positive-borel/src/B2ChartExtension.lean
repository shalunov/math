import B2ChartPush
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


theorem chartTransport.shift (r : chartTransport V j u v)
    (h : chartEnum V L T E)
    (o : ActualAttemptNode V V.omega V.empty I E J π Q u)
    (o' : ActualAttemptNode V V.omega V.empty I E J σ B v)
    (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (wx : V.mem V.omega X) (tx : V.mem T X) (d : V.app j T = T)
    (z : ∀ i, V.mem i T → V.app j i = i) (ux : V.mem u X) :
    ActualAttemptExtends V v (V.app j u) := by
  obtain ⟨n,p,g,m,q,d',sa,sb,lt,s,t⟩ := r
  have y := actual_attempt_shape_rows o sa
  obtain ⟨nw,_,pm,_,_⟩ := actual_attempt_shape_maps o sa
  have y' := actual_attempt_shape_rows o' sb
  obtain ⟨_,rfl,rfl⟩ := sa
  obtain ⟨_,rfl,rfl⟩ := sb
  obtain ⟨nx,x₁⟩ := sharp_ambient_ordered_mem_fields a ux
  obtain ⟨px,gx⟩ := sharp_ambient_ordered_mem_fields a x₁
  have fix := actual_selected_omega_fixed e a b wx
  rw [e.ordered a b ux,e.ordered a b x₁,fix.2 _ nw,chartPathPush e a b wx px nw pm]
  refine ⟨m,q,d',n,p,V.app j g,_,_,rfl,rfl,rfl,rfl,lt,s,?_⟩
  have entries x (xg : V.mem x g) : ∃ i σ, V.mem i V.omega ∧ x = V.ordered i σ := by
    obtain ⟨_,_,_,_,eq,eq',_,_,_,_,_,_,_,l,_⟩ := o
    obtain ⟨_,p₁⟩ := ordered_inj (M := V) eq
    rw [eq'] at p₁
    obtain ⟨_,rfl⟩ := ordered_inj (M := V) p₁
    obtain ⟨i,σ,rfl⟩ := l _ xg
    obtain ⟨_,r⟩ := (y.1 i).mpr ⟨_,xg⟩
    exact ⟨_,_,(pair_domain pm r).2,rfl⟩
  intro i σ τ l k
  obtain ⟨w,c,r₁,r₂⟩ := chartGraphImage e a b gx wx fix.1 fix.2 entries y.2.1 _ l
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) r₂
  obtain ⟨t',w₁,k₁⟩ := t _ _ r₁
  obtain ⟨x,D,g₁,g₂,g₃⟩ := y.2.2.1 _ _ r₁
  have wx₁ := Emb.edge_mem a gx r₁
  have unique := y'.2.1 _ _ _ w₁ k
  subst t'
  exact chartRowPush h e a b tx d z wx₁ g₁ g₂ g₃ k₁


end IU13B2.Dyadic.InternalTree.Loom
