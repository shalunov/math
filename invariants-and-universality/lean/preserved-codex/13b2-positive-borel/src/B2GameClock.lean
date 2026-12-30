import B2AncestryActual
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


structure doubleClock (V : ZFCModel.{0}) (D : V.obj) : Prop where
  map : V.Map D V.omega V.omega
  start : V.app D V.empty = V.empty
  step : ∀ n, V.mem n V.omega → V.app D (V.succ n) = V.succ (V.succ (V.app D n))

theorem doubleClock.build (V : ZFCModel.{0}) : ∃ D, doubleClock V D := by
  obtain ⟨_,p⟩ := V.relate V.omega V.omega (V.env V.omega)
    (fun q => ∃ j, j = V.succ (q 0) ∧ q 1 = V.succ j) (by sets16410)
  obtain ⟨f,m,t⟩ := select p (by
    intro n h
    exact ⟨_,V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ h),_,rfl,rfl⟩)
  obtain ⟨D,a,b⟩ := V.iterate m V.laws.infinity.1.1
  refine ⟨D,a,map_at a b.1,?_⟩
  intro n h
  rw [V.run_eval m a b _ h]
  obtain ⟨_,rfl,e⟩ := t _ (a.2 n h).1
  exact e

theorem doubleClock.cover (d : doubleClock V D) : ∀ k, V.mem k V.omega →
    ∃ n, V.mem n V.omega ∧ (k = V.app D n ∨ k = V.succ (V.app D n)) := by
  have b : ∀ k, V.mem k V.omega → ∃ n j, V.mem n V.omega ∧ V.atPair D n j ∧
      (k = j ∨ k = V.succ j) := by
    refine V.induct (push V.omega (V.env D))
      (fun q => ∃ n j, V.mem n (q 1) ∧ V.atPair (q 2) n j ∧
        (q 0 = j ∨ q 0 = V.succ j)) (by sets16410) ?_ ?_
    · exact ⟨_,_,V.laws.infinity.1.1,(d.map.2 _ V.laws.infinity.1.1).2,.inl d.start.symm⟩
    rintro _ _ ⟨n,j,h,l,e|e⟩
    · exact ⟨n,j,h,l,.inr (congrArg V.succ e)⟩
    refine ⟨_,_,V.laws.infinity.1.2 _ h,(d.map.2 _ (V.laws.infinity.1.2 _ h)).2,.inl ?_⟩
    change V.succ _ = V.app D (V.succ n)
    rw [d.step _ h,map_at d.map l]
    exact congrArg V.succ e
  intro k h
  obtain ⟨n,j,l,m,e⟩ := b _ h
  exact ⟨_,l,(map_at d.map m).symm ▸ e⟩

end IU13B2.Dyadic.InternalTree.Loom
