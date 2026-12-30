import B2NoWordRival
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

variable {C EL ER ML MR Fl Fr Bdy o : V.obj}

theorem firstArenaRank.exists_rank (t : allLiteralTails V) (l : Inaccessible V δ) (X : V.obj) :
    ∃ τ W, rowLimit V τ W ∧ V.mem δ τ ∧ V.mem X (V.app W τ) ∧ firstArenaRank V X δ τ := by
  obtain ⟨η,L,o,d,w,x⟩ := contains_issued_parameter l.1.1 X
  obtain ⟨γ,q⟩ := playCap.make t o
  obtain ⟨H,h⟩ := levels.exists_of_ordinal q.1
  have dg := q.1.1 _ q.2.1 _ d
  have lim := rowLimit.ofNotLast q.1 h (q.1.1 _ dg _ l.2.1) q.2.2.1
  have xg : V.mem X (V.app H γ) := by
    apply h.mono q.1 (at_top _ _) q.2.1
    rwa [h.agree w q.1 (below_top q.2.1) (at_top _ _)]
  obtain ⟨C,c⟩ := V.cut (V.succ γ) (push δ (push H (V.env X)))
    (fun s => V.mem (s 1) (s 0) ∧
      (∀ i, V.mem i (s 0) → ∃ y, V.mem y (s 0) ∧ y = V.succ i) ∧
      ∃ u, V.atPair (s 2) (s 0) u ∧ V.mem (s 3) u) (by sets16410)
  change ∀ a, V.mem a C ↔ V.mem a (V.succ γ) ∧ V.mem δ a ∧
    (∀ i, V.mem i a → ∃ y, V.mem y a ∧ y = V.succ i) ∧
    ∃ u, V.atPair H a u ∧ V.mem X u at c
  obtain ⟨_,m⟩ := h.1
  have gc := (c γ).mpr ⟨at_top _ _,dg,fun _ z => ⟨_,lim.next _ z,rfl⟩,_,(m.2 _ (at_top _ _)).2,xg⟩
  obtain ⟨τ,v,min⟩ := V.laws.foundation _ (nonempty_set gc)
  obtain ⟨a,r,n,y,b,x₀⟩ := (c _).mp v
  obtain rfl := map_at m b
  have ot := ord_mem (ordinal_succ_native q.1) a
  obtain ⟨W,w₀⟩ := levels.exists_of_ordinal ot
  have nx : ∀ i, V.mem i τ → V.mem (V.succ i) τ := by
    intro i im
    obtain ⟨_,y₁,rfl⟩ := n _ im
    exact y₁
  refine ⟨τ,W,⟨ot,w₀,ot.1 _ r _ l.2.1,nx⟩,r,?_,nx,?_⟩
  · rwa [← h.agree w₀ q.1 a (at_top _ _)]
  intro σ P so ps ds ns xs
  apply (ord_compare so ot).resolve_right
  intro st
  have sg := (ordinal_succ_native q.1).1 _ a _ st
  apply min _ st
  exact (c _).mpr ⟨sg,ds,fun _ v => ⟨_,ns _ v,rfl⟩,_,(m.2 _ sg).2,
    by rwa [h.agree ps q.1 sg (at_top _ _)]⟩


end IU13B2.Dyadic.InternalTree.Loom
