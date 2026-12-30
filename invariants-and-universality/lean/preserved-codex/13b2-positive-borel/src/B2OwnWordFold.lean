import B2OwnWordForward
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


theorem jointState.fold (h : markTower V κ B F X) (G : SharpEMDecoder V)
    (q : sharpEMTicketFrame V B X G.C E T)
    (s : jointState V V.omega V.empty X G.C T x x z Z a b)
    (nw : V.mem n V.omega) (m : V.Map z n κ) (l : V.Map Z n κ)
    (p : indexTape V κ V.empty x n z H) (r : indexTape V κ V.empty x n Z R) :
    ∃ c d, jointState V V.omega V.empty X G.C T (V.app H n) (V.app R n) z Z c d := by
  suffices t : ∀ i, V.mem i V.omega → (V.mem i n ∨ i = n) →
      ∃ x y c d, V.atPair H i x ∧ V.atPair R i y ∧
        jointState V V.omega V.empty X G.C T x y z Z c d by
    obtain ⟨x,y,c,d,e,f,u⟩ := t _ nw (.inr rfl)
    rw [map_at p.map e,map_at r.map f]
    exact ⟨_,_,u⟩
  refine V.induct (push n (push H (push R (push V.omega (push V.empty
    (push X (push G.C (push T (push z (V.env Z)))))))))) (fun s =>
    (V.mem (s 0) (s 1) ∨ s 0 = s 1) → ∃ x y c d, V.atPair (s 2) (s 0) x ∧
      V.atPair (s 3) (s 0) y ∧ jointState V (s 4) (s 5) (s 6) (s 7) (s 8) x y (s 9) (s 10) c d)
    (by repeat' first | apply jointState.form | apply ZFCModel.D.imp | apply ZFCModel.D.some |
          apply ZFCModel.D.both | sets16410) ?_ ?_
  · exact fun _ => ⟨_,_,_,_,p.2.1,r.2.1,s⟩
  intro i iw ih u
  change V.mem (V.succ i) n ∨ V.succ i = n at u
  have v : V.mem i n := u.elim (fun d => (ord_mem V.omega_ord nw).1 _ d _ (at_top _ _))
    (fun d => d ▸ at_top V i)
  obtain ⟨x,y,c,d,g,k,e⟩ := ih (.inl v)
  change V.atPair H i x at g
  change V.atPair R i y at k
  obtain rfl := (map_at p.map g).symm
  obtain rfl := (map_at r.map k).symm
  obtain ⟨_,a₁⟩ := p.step nw m v
  obtain ⟨_,b₁⟩ := r.step nw l v
  obtain ⟨c',d',w⟩ := jointState.forward h G q e (m.2 _ v).1 (l.2 _ v).1 (m.2 _ v).2
    (l.2 _ v).2 (pair_domain p.map g).2 (pair_domain r.map k).2 a₁ b₁
  exact ⟨_,_,c',d',(p.map.2 _ (natIncrement nw v)).2,(r.map.2 _ (natIncrement nw v)).2,w⟩

end IU13B2.Dyadic.InternalTree.Loom
