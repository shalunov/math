import B2ChartTree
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


/-- Uniqueness is proved inside the model, including at nonstandard
    indices. The induction retains all previous rows, not just the last. -/
theorem chartRecursion.unique {J' : V.obj}
    (a : chartRecursion V L L' I J J' π R) (b : chartRecursion V L L' I J J' π Q)
    (d : chartForward V I)
    (t : ∀ n, V.mem n V.omega → ∃ k i j, chartPred V I k n ∧
      StageArrow V J k (V.succ n) i ∧ StageArrow V J' k (V.succ n) j) : R = Q := by
  obtain ⟨B,m⟩ := a.domain
  obtain ⟨D,l⟩ := b.domain
  have u : ∀ n, V.mem n V.omega → ∀ k x y, (V.mem k n ∨ k = n) →
      V.atPair R k x → V.atPair Q k y → x = y := by
    refine V.induct (push R (V.env Q)) (fun s => ∀ k x y, (V.mem k (s 0) ∨ k = s 0) →
      V.atPair (s 1) k x → V.atPair (s 2) k y → x = y) (by sets16410) ?_ ?_
    · intro k x y z p q
      change V.mem k V.empty ∨ k = V.empty at z
      rcases z with e|rfl
      · exact (V.laws.empty_spec _ e).elim
      exact (map_at m p).symm.trans (a.start.trans (b.start.symm.trans (map_at l q)))
    intro n nw ih k x y z p q
    change V.mem k (V.succ n) ∨ k = V.succ n at z
    rcases z with w|rfl
    · exact ih k x y ((V.mem_succ _ _).mp w) p q
    obtain ⟨r,i,j,pred,left,right⟩ := t _ nw
    obtain ⟨rw₁,rn⟩ := pred.early d nw
    have e₁ := ih r _ _ rn (m.2 _ rw₁).2 (l.2 _ rw₁).2
    have e₂ := ih n _ _ (.inr rfl) (m.2 _ nw).2 (l.2 _ nw).2
    have g := a.next _ _ _ _ nw pred left right
    have h := b.next _ _ _ _ nw pred left right
    rw [e₁,e₂] at g
    have sw := V.laws.infinity.1.2 _ nw
    exact (map_at m p).symm.trans ((g.unique h (a.maps _ sw) (b.maps _ sw)).trans (map_at l q))
  have l' : V.Map Q V.omega B :=
    ⟨l.1,fun x w => ⟨u _ w x _ _ (.inr rfl) (m.2 _ w).2 (l.2 _ w).2 ▸
      (m.2 x w).1,(l.2 _ w).2⟩⟩
  exact V.map_ext m l' (fun i z => u _ z i _ _ (.inr rfl) (m.2 _ z).2 (l.2 _ z).2)


end IU13B2.Dyadic.InternalTree.Loom
