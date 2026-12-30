import B2PaddedZip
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


theorem roundClock.split (p : roundClock V T Z J) (w : V.mem k V.omega) :
    ∃ i, V.mem i V.omega ∧ ((k = V.app Z i ∧ V.mem i T) ∨ k = V.app J i) := by
  obtain ⟨i,a,e|e⟩ := p.cover _ w
  · by_cases h : V.mem i T
    · exact ⟨_,a,.inl ⟨e,h⟩⟩
    exact ⟨_,a,.inr (e.trans (p.pad _ a h).symm)⟩
  exact ⟨_,a,.inr e⟩

def activeStages (V : ZFCModel.{0}) (T J X : V.obj) :=
  ∀ k, V.mem k X ↔ ∃ i, V.mem i V.omega ∧ V.mem i T ∧ k = V.app J i

theorem roundClock.markers (p : roundClock V T Z J) : ∃ X, activeStages V T J X := by
  obtain ⟨X,u⟩ := V.cut V.omega (push V.omega (push T (V.env J)))
    (fun q => ∃ i, V.mem i (q 1) ∧ V.mem i (q 2) ∧ V.atPair (q 3) i (q 0)) (by sets16410)
  refine ⟨X,?_⟩
  intro k
  constructor
  · intro s
    obtain ⟨_,i,a,b,g⟩ := (u _).mp s
    exact ⟨_,a,b,(map_at p.mark g).symm⟩
  rintro ⟨i,a,b,rfl⟩
  exact (u _).mpr ⟨(p.mark.2 _ a).1,_,a,b,(p.mark.2 _ a).2⟩

theorem activeStages.clear (h : activeStages V T J X) (p : roundClock V T Z J)
    (w : V.mem i V.omega) : ¬V.mem (V.app Z i) X := by
  intro y
  obtain ⟨j,a,b,e⟩ := (h _).mp y
  exact p.slot a b w e.symm

theorem activeStages.atMark (h : activeStages V T J X) (p : roundClock V T Z J)
    (w : V.mem i V.omega) : V.mem (V.app J i) X ↔ V.mem i T := by
  refine ⟨fun y => ?_,fun b => (h _).mpr ⟨_,w,b,rfl⟩⟩
  obtain ⟨j,a,b,e⟩ := (h _).mp y
  obtain rfl := p.unique w a (.inr rfl) (.inr e)
  exact b

theorem activeStages.keep (h : activeStages V T J X) (p : roundClock V T Z J)
    (m : V.Map B V.omega Ω) :
    ∃ A, V.Map A X Ω ∧ ∀ i, V.mem i V.omega → V.mem i T → V.app A (V.app J i) = V.app B i := by
  obtain ⟨_,r⟩ := V.relate X Ω (push V.omega (push J (V.env B)))
    (fun q => ∃ i, V.mem i (q 2) ∧ V.atPair (q 3) i (q 0) ∧ V.atPair (q 4) i (q 1)) (by sets16410)
  obtain ⟨A,a,v⟩ := select r (by
    intro k w
    obtain ⟨i,b,_,rfl⟩ := (h _).mp w
    exact ⟨_,(m.2 _ b).1,_,b,(p.mark.2 _ b).2,(m.2 _ b).2⟩)
  refine ⟨A,a,?_⟩
  intro i w b
  obtain ⟨j,u,e,z⟩ := v _ ((h.atMark p w).mpr b)
  obtain rfl := p.unique w u (.inr rfl) (.inr (map_at p.mark e).symm)
  exact (map_at m z).symm

end IU13B2.Dyadic.InternalTree.Loom
