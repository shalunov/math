import B2OwnPathOut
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


variable {J₁ U₁ E₁ C₁ R₁ F₁ A₁ L₀ L₁ D₀ D₁ E₀ W₀ R₀ : V.obj}
variable {a₂ : issuedArena G a₀ ξ}

variable {M₁ M₂ J₂ x₁ y₁ X₁ X₂ O₁ O₂ R₂ : V.obj}
variable {s₁ : arenaSetup a₂ D i J K F A f}

variable {s₂ s₃ s₄ : turnState V} {b₂ b₃ b₄ : turnRecord V} {bit : Prop}

variable {a₄ : V.obj → turnState V} {b₅ : V.obj → turnRecord V}

structure turnCodes (V : ZFCModel.{0}) (u : V.obj → turnState V) (v : V.obj → turnRecord V) : Prop where
  left : timeCode V (fun n => (u n).X)
  right : timeCode V (fun n => (v n).B)
  leftMap : timeCode V (fun n => (u n).j)
  rightMap : timeCode V (fun n => (v n).k)
  leftEdge : timeCode V (fun n => (v n).e)
  rightEdge : timeCode V (fun n => (v n).E)
  leftWidth : timeCode V (fun n => (v n).w)
  rightWidth : timeCode V (fun n => (v n).t)
  parent : timeCode V (fun n => (v n).p)
  state : timeCode V (fun n => (u n).position)
  word : timeCode V (fun n => (v n).g)
  length : timeCode V (fun n => (v n).l)

theorem timeCode.paired {l r : V.obj → V.obj} (a : timeCode V l) (b : timeCode V r) :
    ∃ L R U, V.Map L V.omega U ∧ V.Map R V.omega U ∧
      (∀ i, V.mem i V.omega → V.app L i = l i) ∧ ∀ i, V.mem i V.omega → V.app R i = r i := by
  obtain ⟨L,A,h,g⟩ := a
  obtain ⟨R,B,u,v⟩ := b
  exact ⟨L,R,V.sUnion (V.pair A B),fixedMapUp (fun _ w =>
    (V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),w⟩) h,
    fixedMapUp (fun _ w => (V.laws.union_spec _ _).mpr
      ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),w⟩) u,g,v⟩

theorem timeCode.natural {l : V.obj → V.obj} (a : timeCode V l)
    (v : ∀ i, V.mem i V.omega → V.mem (l i) V.omega) :
    ∃ L, V.Map L V.omega V.omega ∧ ∀ i, V.mem i V.omega → V.app L i = l i := by
  obtain ⟨L,_,m,e⟩ := a
  exact ⟨L,⟨m.1,fun i w => ⟨(e _ w).symm ▸ v i w,(m.2 i w).2⟩⟩,e⟩

theorem turnLine.clock (h : turnLine a₂ D i J f x y a₄ b₅) (c : turnCodes V a₄ b₅) :
    ∃ Δ Z H d, roundClock V Δ Z H ∧ V.Map d V.omega V.omega ∧
      (∀ n, V.mem n V.omega → V.app d n = (b₅ n).l) ∧
      ∀ n, V.mem n V.omega → (V.mem n Δ ↔ (b₅ n).l ≠ V.empty) := by
  obtain ⟨d,m,e⟩ := c.length.natural (fun _ w => (h.action _ w).length)
  obtain ⟨Δ,p⟩ := V.cut V.omega (push d (V.env V.empty))
    (fun s => ¬V.atPair (s 1) (s 0) (s 2)) (by sets16410)
  obtain ⟨Z,H,r⟩ := roundClock.build V Δ
  refine ⟨Δ,Z,H,d,r,m,e,?_⟩
  intro n w
  rw [p,and_iff_right w,←e _ w]
  exact not_congr ⟨fun z => map_at m z,fun z => z ▸ (m.2 n w).2⟩

end IU13B2.Dyadic.InternalTree.Loom
