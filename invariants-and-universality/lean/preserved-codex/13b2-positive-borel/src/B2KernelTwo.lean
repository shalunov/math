import B2CompressActual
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



theorem pairRows (u : V.mem x W) (v : V.mem y W) :
    ∃ b, V.Map b (V.pair V.empty (V.succ V.empty)) W ∧
      V.atPair b V.empty x ∧ V.atPair b (V.succ V.empty) y := by
  let D := V.pair V.empty (V.succ V.empty)
  obtain ⟨R,r⟩ := V.relate D W (push V.empty (push x (V.env y))) (fun s =>
    (s 0 = s 2 ∧ s 1 = s 3) ∨ (s 0 ≠ s 2 ∧ s 1 = s 4)) (by int16410)
  change V.Rel D W R (fun i z => (i = V.empty ∧ z = x) ∨ (i ≠ V.empty ∧ z = y)) at r
  obtain ⟨b,m,k⟩ := select r (fun i _ => by
    by_cases w : i = V.empty
    · exact ⟨_,u,.inl ⟨w,rfl⟩⟩
    exact ⟨_,v,.inr ⟨w,rfl⟩⟩)
  have a : V.mem V.empty D := (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  have c : V.mem (V.succ V.empty) D := (V.laws.pair_spec _ _ _).mpr (.inr rfl)
  have h := (k _ a).elim And.right (fun e => (e.1 rfl).elim)
  have t := (k _ c).elim (fun e => (nonempty_set (at_top V V.empty) e.1).elim) And.right
  exact ⟨_,m,by rw [← h]; exact (m.2 _ a).2,by rw [← t]; exact (m.2 _ c).2⟩

theorem rowEnvelope (h : Inaccessible V σ) (w : levels V σ H') (a : A = V.app H' σ)
    (r : subtreeRoster V A I K E W) (u : V.mem x W) :
    ∃ T, V.mem T A ∧ transportBound V T x := by
  subst A
  obtain ⟨f,s',rfl,d,_⟩ := r.1 _ u
  refine ⟨_,rank_union_mem h w (rank_union_mem h w d),?_⟩
  intro g b k i z e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) k
  exact twiceUnion.right e


end IU13B2.Dyadic.InternalTree.Loom
