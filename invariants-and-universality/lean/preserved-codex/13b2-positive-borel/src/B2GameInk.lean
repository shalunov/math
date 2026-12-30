import B2GameTapes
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


variable {ω₁ J₁ U₁ E₁ y₁ b₁ o₁ : V.obj}
variable {C₁ O₁ R₁ F₁ E₂ A₁ M₁ V₁ Y₂ : V.obj}
variable {L₀ L₁ D₀ D₁ E₀ W₀ R₀ J₂ L₂ D₂ : V.obj}

theorem roundInk.build (n : V.Map N X V.omega) (l : V.Map L X (C V)) (r : V.Map R X (C V)) :
    ∃ B, roundInk V X N L R B := by
  obtain ⟨B,b⟩ := V.cut X (push N (push R (V.env V.omega)))
    (fun q => ∃ s i j, V.atPair (q 1) (q 0) i ∧ V.atPair (q 2) (q 0) s ∧
      V.mem j (q 3) ∧ i = V.succ j ∧ V.mem j s) (by sets16410)
  change ∀ x, V.mem x B ↔ V.mem x X ∧
    ∃ s i j, V.atPair N x i ∧ V.atPair R x s ∧ V.mem j V.omega ∧ i = V.succ j ∧ V.mem j s at b
  refine ⟨B,n,l,r,?_⟩
  intro a c u v e
  rw [b]
  refine ⟨fun t => ⟨v,_,_,_,(n.2 _ v).2,(r.2 _ v).2,(n.2 _ u).1,e,t⟩,?_⟩
  rintro ⟨_,s,i,j,h,g,w,f,p⟩
  rw [map_at r g,V.succ_inj (n.2 _ u).1 w (e.symm.trans ((map_at n h).trans f))]
  exact p

def nextInk (V : ZFCModel.{0}) (N L R a b : V.obj) (p : Prop) :=
  V.app N b = V.succ (V.app N a) ∧
    writeBit V (V.app N a) (V.app L a) (V.app L b) p ∧
    MatchesWord V (V.app R a) (V.app R b) (V.app N a)

theorem roundInk.read (h : roundInk V X N L R B)
    (a₀ : V.app N a = V.empty)
    (m : gamePath V X a D₀ D₁ x U) (v : playRead V true U B y)
    (z : ∀ b c, V.mem b X → V.atPair D₀ b c → nextInk V N L R b c False)
    (o : ∀ b c, V.mem b X → V.atPair D₁ b c → nextInk V N L R b c True) :
    ∀ i, V.mem i V.omega → recordsAt V N L R x y U i := by
  apply record_all m.1 h
  · rwa [map_at m.1 m.2.1]
  intro i w e
  obtain ⟨u,b⟩ := m.1.2 _ w
  obtain ⟨l,c⟩ := m.1.2 _ (V.laws.infinity.1.2 _ w)
  have r : nextInk V N L R (V.app U i) (V.app U (V.succ i)) (V.mem i x) := by
    rcases m.2.2 _ w _ _ b c with ⟨t,g⟩|⟨t,g⟩
    · rw [eq_true t]
      exact o _ _ u g
    rw [eq_false t]
    exact z _ _ u g
  have f := h.2.2.2 _ _ u l r.1
  unfold nextInk at r
  rw [e.1] at r f
  refine ⟨r.1,r.2.1.agree e.2.1 Iff.rfl,?_⟩
  intro k p
  rcases (V.mem_succ _ _).mp p with d|d
  · exact (e.2.2 _ d).trans (r.2.2 _ d)
  rw [d,f,v _ w]
  constructor
  · rintro ⟨_,j,rfl,q,t⟩
    exact (map_at m.1 q).symm ▸ t
  exact fun t => ⟨_,_,rfl,c,t⟩

end IU13B2.Dyadic.InternalTree.Loom
