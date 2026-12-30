import B2GameSpacing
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

def writeBit (V : ZFCModel.{0}) (i a b : V.obj) (p : Prop) :=
  MatchesWord V a b i ∧ (V.mem i b ↔ p)

theorem writeBit.agree {p : Prop} (h : writeBit V i a b p) (s : MatchesWord V x a i)
    (t : V.mem i x ↔ p) : MatchesWord V x b (V.succ i) := by
  intro k b'
  rcases (V.mem_succ _ _).mp b' with u|rfl
  · exact (s _ u).trans (h.1 _ u)
  exact t.trans h.2.symm

def roundInk (V : ZFCModel.{0}) (X N L R B : V.obj) :=
  V.Map N X V.omega ∧ V.Map L X (C V) ∧ V.Map R X (C V) ∧
    ∀ a b, V.mem a X → V.mem b X →
      V.app N b = V.succ (V.app N a) →
      (V.mem (V.app N a) (V.app R b) ↔ V.mem b B)

def recordsAt (V : ZFCModel.{0}) (N L R x y U i : V.obj) :=
  V.app N (V.app U i) = i ∧
    MatchesWord V x (V.app L (V.app U i)) i ∧ MatchesWord V y (V.app R (V.app U i)) i

theorem record_all (m : V.Map U V.omega X) (h : roundInk V X N L R B)
    (a : V.app N (V.app U V.empty) = V.empty)
    (u : ∀ n, V.mem n V.omega → recordsAt V N L R x y U n →
      recordsAt V N L R x y U (V.succ n)) : ∀ n, V.mem n V.omega → recordsAt V N L R x y U n := by
  have t : ∀ n, V.mem n V.omega → ∃ s b c, V.atPair U n s ∧ V.atPair N s n ∧
      V.atPair L s b ∧ V.atPair R s c ∧ MatchesWord V x b n ∧ MatchesWord V y c n := by
    have aux i (w : V.mem i V.omega) (r : recordsAt V N L R x y U i) :
        ∃ s b c, V.atPair U i s ∧ V.atPair N s i ∧
          V.atPair L s b ∧ V.atPair R s c ∧ MatchesWord V x b i ∧ MatchesWord V y c i := by
      have j := m.2 _ w
      refine ⟨_,_,_,j.2,?_,(h.2.1.2 _ j.1).2,(h.2.2.1.2 _ j.1).2,r.2⟩
      have e := (h.1.2 _ j.1).2
      rwa [r.1] at e
    refine V.induct (push U (push N (push L (push R (push x (V.env y))))))
      (fun q => ∃ s b c, V.atPair (q 1) (q 0) s ∧ V.atPair (q 2) s (q 0) ∧
        V.atPair (q 3) s b ∧ V.atPair (q 4) s c ∧ MatchesWord V (q 5) b (q 0) ∧
          MatchesWord V (q 6) c (q 0)) (by unfold MatchesWord; sets16410) ?_ ?_
    · exact aux _ V.laws.infinity.1.1 ⟨a,fun _ k => (V.laws.empty_spec _ k).elim,
        fun _ k => (V.laws.empty_spec _ k).elim⟩
    rintro i w ⟨s,b,c,t,j,l,r,p⟩
    apply aux _ (V.laws.infinity.1.2 _ w)
    apply u _ w
    unfold recordsAt
    change V.atPair U i s at t
    rw [map_at m t,map_at h.1 j,map_at h.2.1 l,map_at h.2.2.1 r]
    exact ⟨rfl,p⟩
  intro n w
  obtain ⟨s,b,c,j,k,l,r,p⟩ := t _ w
  unfold recordsAt
  rw [map_at m j,map_at h.1 k,map_at h.2.1 l,map_at h.2.2.1 r]
  exact ⟨rfl,p⟩

end IU13B2.Dyadic.InternalTree.Loom
