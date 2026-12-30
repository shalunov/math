import B2FixedTreeRoom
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

theorem fixedOmegaGraph (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (wx : V.mem V.omega X) (fx : V.mem f X) (m : V.Map f V.omega D)
    (s : ∀ i, V.mem i V.omega → V.app j (V.app f i) = V.app f i) :
    V.app j f = f := by
  have z := actual_selected_omega_fixed e a b wx
  apply V.laws.ext
  intro t
  have p y (q : V.mem y f) : ∃ i x, V.mem i V.omega ∧ y = V.ordered i x := by
    obtain ⟨i,h,rfl⟩ := m.1 y q
    exact ⟨i,_,h,rfl⟩
  constructor
  · intro u
    obtain ⟨i,x,r,rfl⟩ := chartGraphImage e a b fx wx z.1 z.2 p
      (fun _ _ _ h h' => (map_at m h).symm.trans (map_at m h')) t u
    have h := (pair_domain m r).1
    rw [← map_at m r,s _ h]
    exact (m.2 _ h).2
  intro u
  obtain ⟨i,h,rfl⟩ := m.1 t u
  have y := e.atPair a b fx (m.2 _ h).2
  rw [z.2 _ h,s _ h] at y
  exact y

theorem chartEnum.stationary (l : chartEnum V L T E)
    (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (h : chartSmall V X) (wx : V.mem V.omega X) (tx : V.mem T X)
    (z : ∀ i, V.mem i T → V.app j i = i) :
    V.mem E X ∧ V.app j E = E := by
  have m := l.1.choose_spec
  have f i (iw : V.mem i V.omega) : V.mem (V.app E i) X :=
    h.map (V.refl_bound _) (a _ wx) (l.2 _ iw).2.1 (fun _ p => a _ tx _ ((l.2 _ iw).1 _ p))
  have g : V.mem E X := by
    apply h.graph (V.refl_bound _) (a _ wx) _
      (fun _ _ _ p q => (map_at m p).symm.trans (map_at m q))
    intro t u
    obtain ⟨i,iw,rfl⟩ := m.1 t u
    exact ⟨i,_,iw,f _ iw,rfl⟩
  refine ⟨g,fixedOmegaGraph e a b wx g m ?_⟩
  intro i iw
  obtain ⟨v,r,_⟩ := l.2 i iw
  exact fixedOmegaGraph e a b wx (f i iw) r (fun _ w => z _ (v _ (r.2 _ w).1))

theorem fixedOnPairs (h : ActualAttemptNode V w z I E J π Q x)
    (c : ∀ i y, V.atPair π i y → V.atPair ρ i y) :
    ActualAttemptNode V w z I E J ρ Q x := by
  obtain ⟨n,p,g,a,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,v₁₀,u,r,l⟩ := h
  refine ⟨n,p,g,a,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,v₁₀,u,?_,l⟩
  intro σ v t b
  obtain ⟨_,_,_,_,m⟩ := u _ _ v
  obtain ⟨i,_,rfl⟩ := m.1.map.1 t b
  exact c _ _ (r σ v _ b)

end IU13B2.Dyadic.InternalTree.Loom
