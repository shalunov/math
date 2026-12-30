import B2OwnBoundReady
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


variable {u₁ v₁ : V.obj → V.obj}

theorem timeCode.shift (t : timeCode V u₁) : timeCode V (fun n => u₁ (V.succ n)) := by
  obtain ⟨f,U,m,e⟩ := t
  obtain ⟨R,r⟩ := V.relate V.omega U (V.env f)
    (fun s => ∃ i, i = V.succ (s 0) ∧ V.atPair (s 2) i (s 1)) (by sets16410)
  change V.Rel V.omega U R (fun x y => ∃ i, i = V.succ x ∧ V.atPair f i y) at r
  obtain ⟨g,q,k⟩ := select r (fun i w =>
    ⟨_,(m.2 _ (V.laws.infinity.1.2 _ w)).1,_,rfl,(m.2 _ (V.laws.infinity.1.2 _ w)).2⟩)
  refine ⟨_,_,q,fun i w => ?_⟩
  obtain ⟨_,rfl,j⟩ := k _ w
  exact (map_at m j).symm.trans (e _ (V.laws.infinity.1.2 _ w))

theorem timeCode.split (t : timeCode V (fun n => V.ordered (u₁ n) (v₁ n))) :
    timeCode V u₁ ∧ timeCode V v₁ := by
  obtain ⟨f,U,m,e⟩ := t
  let B := V.sUnion (V.sUnion U)
  have b (i) (w : V.mem i V.omega) : V.mem (u₁ i) B ∧ V.mem (v₁ i) B := by
    have a := (m.2 _ w).1
    rw [e i w] at a
    have z : V.mem (V.pair (u₁ i) (v₁ i)) (V.sUnion U) :=
      (V.laws.union_spec _ _).mpr ⟨_,a,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
    constructor
    · exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr ⟨_,a,
        (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
    exact (V.laws.union_spec _ _).mpr ⟨_,z,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
  have field (i) (w : V.mem i V.omega) : V.atPair f i (V.ordered (u₁ i) (v₁ i)) :=
    by have a := (m.2 _ w).2; rw [e i w] at a; exact a
  constructor
  · obtain ⟨R,r⟩ := V.relate V.omega B (V.env f)
      (fun s => ∃ y z, z = V.ordered (s 1) y ∧ V.atPair (s 2) (s 0) z) (by sets16410)
    change V.Rel V.omega B R (fun i x => ∃ y z, z = V.ordered x y ∧ V.atPair f i z) at r
    obtain ⟨g,q,k⟩ := select r (fun i w => ⟨_,(b i w).1,_,_,rfl,field _ w⟩)
    refine ⟨_,_,q,fun i w => ?_⟩
    obtain ⟨_,_,rfl,j⟩ := k _ w
    exact (ordered_inj (M:=V) ((map_at m j).symm.trans (e _ w))).1
  obtain ⟨R,r⟩ := V.relate V.omega B (V.env f)
    (fun s => ∃ x z, z = V.ordered x (s 1) ∧ V.atPair (s 2) (s 0) z) (by sets16410)
  change V.Rel V.omega B R (fun i y => ∃ x z, z = V.ordered x y ∧ V.atPair f i z) at r
  obtain ⟨g,q,k⟩ := select r (fun i w => ⟨_,(b i w).2,_,_,rfl,field _ w⟩)
  refine ⟨_,_,q,fun i w => ?_⟩
  obtain ⟨_,_,rfl,j⟩ := k _ w
  exact (ordered_inj (M:=V) ((map_at m j).symm.trans (e _ w))).2

end IU13B2.Dyadic.InternalTree.Loom
