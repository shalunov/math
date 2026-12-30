import B2OwnClubPair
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


theorem clubCode.equal (c : clubCode V κ f D B) (h : Inaccessible V κ)
    (tower : markTower V κ B F X) (q : goodMarkedSet V κ B X J)
    (closed : ∀ j, V.mem j J → V.mem V.omega j ∧ shiftClosed V j ∧ closesGraph V f j)
    (l : V.mem i J) (xi : V.mem x i) (a : V.mem V.omega x) (r : shiftClosed V x)
    (w : V.mem n V.omega) (p : markedTuple V J i n z) (t : markedTuple V J i n Z) :
    V.atPair D x z ↔ V.atPair D x Z := by
  by_cases ne : n = V.empty
  · subst n
    rw [V.map_ext p.1 t.1 (fun _ v => (V.laws.empty_spec _ v).elim)]
  have o := h.1.1
  have ik := q.ordinals _ l
  have xk := o.1 _ ik _ xi
  have aux {z} (u : markedTuple V J i n z) :
      V.Map z n κ ∧ (∀ t j, V.atPair z t j → closesGraph V f j) ∧
      ∃ b, prefixWord V κ V.empty x n z b ∧ digitWord V κ V.omega (V.succ n) b := by
    have m : V.Map z n κ := ⟨u.1.1,fun _ d => ⟨q.ordinals _ (u.1.2 _ d).1,(u.1.2 _ d).2⟩⟩
    have s (t j) (p : V.atPair z t j) := closed _ (pair_domain u.1 p).2
    obtain ⟨b,e⟩ := prefixWord.make xk w m
    refine ⟨m,fun _ _ p => (s _ _ p).2.2,b,e,e.digits w
      ⟨⟨m,u.2.2⟩,fun _ _ p => ⟨(s _ _ p).1,(s _ _ p).2.1⟩⟩ a r ?_⟩
    intro k d
    rcases o.2.2 _ _ ik (m.2 _ d).1 with e|e|e
    · exact e ▸ xi
    · exact o.2.1 _ (m.2 _ d).1 _ e _ xi
    exact (u.2.1 _ d e).elim
  obtain ⟨m,u,b,r₀,v⟩ := aux p
  obtain ⟨m',u',b',r₁,v'⟩ := aux t
  have s := o.1 _ h.2.1 _ (sharp_tag_natural V 1)
  have j := o.2.1 _ ik _ (closed _ l).1 _ (sharp_tag_natural V 1)
  obtain ⟨a,d,ma,md,e,g,k,z₀⟩ := r₀.pad_pair r₁ w m m' xi (tower.ordIn s) j
    (fun _ p => tower.ordIn p)
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  obtain ⟨E,P,I,T,R,W,frame,read⟩ := sharp_actual_em_literal_frame_rows G X B
  have state : jointState V V.omega V.empty X G.C T (V.succ V.empty) (V.succ V.empty) b b' a d := by
    refine ⟨ma,md,?_,e,g,k⟩
    obtain ⟨j,_,syn,env,eq,_,y⟩ := frame
    intro b v
    rw [y]
    exact q.tails _ l j ⟨⟨_,syn⟩,env⟩ _ (eq ▸ v) _ w _ _ p t _ _ ma md z₀
  have sw := V.laws.infinity.1.2 _ w
  obtain ⟨L,o₀⟩ := tower.tape s sw r₀.map
  obtain ⟨L',o₁⟩ := tower.tape s sw r₁.map
  obtain ⟨_,_,st⟩ := state.fold tower G frame sw r₀.map r₁.map o₀ o₁
  exact (c.read o w ne m r₀ v u o₀).symm.trans ((st.mark G read).trans (c.read o w ne m' r₁ v' u' o₁))

end IU13B2.Dyadic.InternalTree.Loom
