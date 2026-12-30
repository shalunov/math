import B2OwnIndexGraph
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


theorem markTower.append (h : markTower V κ B F X) (r : V.mem i κ) (v : V.mem a κ)
    (p : ∀ t, V.mem t a → shiftHit V X i t) : shiftHit V X i a := by
  obtain ⟨f,u,m,d⟩ := h.graph r v p
  obtain ⟨j,U,e,R,ir,fr⟩ := h.two (h.ordIn r) u
  have z : relativeTicket V (fun W s =>
      V.mem (s 0) (s 1) ∨ ∃ t, V.mem t W ∧ V.atPair (s 2) t (s 0)) :=
    (relativeTicket.mem _ _ _).either (relativeTicket.some (relativeTicket.atPair _ _ _ _))
  obtain ⟨y,w,c⟩ := h.row e R z (push i (fun _ => f)) (by rintro (_|k); exact ir; exact fr)
  change ∀ x, V.mem x y ↔ V.mem x U ∧ (V.mem x i ∨ ∃ t, V.mem t U ∧ V.atPair f t x) at c
  have tr := sharp_marked_stage_transitive (ord_mem h.regular.1.1 e) (h.stable e R)
  have dom (t x) (q : V.atPair f t x) := sharp_ambient_ordered_mem_fields tr (tr _ fr _ q)
  have row : shiftRow V i a f y := by
    refine ⟨fun _ b => (c _).mpr ⟨tr _ ir _ b,.inl b⟩,?_,?_⟩
    · intro t b
      have q := (m.2 _ b).2
      exact ⟨_,(c _).mpr ⟨(dom _ _ q).2,.inr ⟨_,(dom _ _ q).1,q⟩⟩,q⟩
    intro x b
    rcases ((c _).mp b).2 with p|⟨t,_,q⟩
    · exact .inl p
    exact .inr ⟨_,(pair_domain m q).1,q⟩
  refine ⟨y,w,f,u,⟨m.1,?_⟩,row,?_⟩
  · intro t b
    obtain ⟨z,w,r⟩ := row.2.1 _ b
    exact ⟨(map_at m r).symm ▸ w,(m.2 _ b).2⟩
  intro t b x _ q
  rw [← map_at m q]
  obtain ⟨g,G⟩ := d _ b
  have lt (k) (l : V.mem k t) : V.app f k = V.app g k := by
    obtain ⟨_,n⟩ := d _ ((ord_mem h.regular.1.1 v).1 _ b _ l)
    exact (n.at G (ord_mem (ord_mem h.regular.1.1 v) b) l).symm
  refine ⟨G.2.1.1,?_,?_⟩
  · intro k l
    exact ⟨_,(lt k l).symm ▸ (G.1.2 _ l).1,(m.2 k ((ord_mem h.regular.1.1 v).1 _ b _ l)).2⟩
  intro z a
  rcases G.2.1.2.2 _ a with p|⟨k,l,y⟩
  · exact .inl p
  refine .inr ⟨k,l,?_⟩
  rw [← map_at G.1 y,← lt _ l]
  exact (m.2 k ((ord_mem h.regular.1.1 v).1 _ b _ l)).2

end IU13B2.Dyadic.InternalTree.Loom
