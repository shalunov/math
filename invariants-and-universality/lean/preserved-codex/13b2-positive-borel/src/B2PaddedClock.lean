import B2GamePayoffs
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


variable {ω₁ J₁ U₁ E₁ y₁ b₁ o₁ : V.obj}
variable {C₁ O₁ R₁ F₁ E₂ A₁ M₁ V₁ Y₂ : V.obj}
variable {L₀ L₁ D₀ D₁ E₀ W₀ R₀ J₂ L₂ D₂ : V.obj}

structure roundClock (V : ZFCModel.{0}) (T Z J : V.obj) : Prop where
  start : V.app Z V.empty = V.empty
  base : V.Map Z V.omega V.omega
  mark : V.Map J V.omega V.omega
  issue : ∀ i, V.mem i V.omega → V.mem i T → V.app J i = V.succ (V.app Z i)
  pad : ∀ i, V.mem i V.omega → ¬V.mem i T → V.app J i = V.app Z i
  back : ∀ i, V.mem i V.omega → V.app Z (V.succ i) = V.succ (V.app J i)

theorem roundClock.build (V : ZFCModel.{0}) (T : V.obj) : ∃ Z J, roundClock V T Z J := by
  obtain ⟨_,q⟩ := V.relate V.omega V.omega (V.env V.omega)
    (fun s => s 1 = V.succ (s 0)) (by sets16410)
  obtain ⟨D₀,l,t⟩ := select q (fun _ w => ⟨_,V.laws.infinity.1.2 _ w,rfl⟩)
  change ∀ i, V.mem i V.omega → V.app D₀ i = V.succ i at t
  obtain ⟨D₁,m,b⟩ := sequence_of_choices l l
  have h : playMachine V V.omega V.empty D₀ D₁ := ⟨V.laws.infinity.1.1,l,m⟩
  obtain ⟨Z,z,v,a⟩ := h.path T
  obtain ⟨_,r⟩ := V.relate V.omega V.omega (push T (V.env Z))
    (fun q => ∃ i, V.atPair (q 3) (q 0) i ∧
      ((V.mem (q 0) (q 2) ∧ q 1 = V.succ i) ∨ (¬V.mem (q 0) (q 2) ∧ q 1 = i))) (by sets16410)
  obtain ⟨J,j,p⟩ := select r (by
    intro i w
    have e := z.2 _ w
    by_cases g : V.mem i T
    · exact ⟨_,V.laws.infinity.1.2 _ e.1,_,e.2,.inl ⟨g,rfl⟩⟩
    exact ⟨_,e.1,_,e.2,.inr ⟨g,rfl⟩⟩)
  have s i (w : V.mem i V.omega) :
      (V.mem i T ∧ V.app J i = V.succ (V.app Z i)) ∨
        (¬V.mem i T ∧ V.app J i = V.app Z i) := by
    obtain ⟨k,f,u⟩ := p _ w
    change V.atPair Z i k at f
    rw [map_at z f]
    exact u
  refine ⟨Z,J,map_at z v,z,j,fun _ w u => ((s _ w).resolve_right
    (fun e => e.1 u)).2,fun _ w u => ((s _ w).resolve_left (fun e => u e.1)).2,?_⟩
  intro i w
  have c := z.2 _ w
  rcases a _ w _ _ c.2 (z.2 _ (V.laws.infinity.1.2 _ w)).2 with ⟨i₁,t₁⟩|⟨i₁,t₁⟩
  · rw [← map_at m t₁,b _ c.1,t _ (l.2 _ c.1).1,t _ c.1,
      ((s _ w).resolve_right (fun e => e.1 i₁)).2]
  rw [← map_at l t₁,t _ c.1,((s _ w).resolve_left (fun e => i₁ e.1)).2]

end IU13B2.Dyadic.InternalTree.Loom
