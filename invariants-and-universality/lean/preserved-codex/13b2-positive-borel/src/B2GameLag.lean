import B2GameTurns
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

theorem pairTick (w : V.mem i V.omega) (s : V.mem j i) :
    V.mem (V.succ j) (V.succ i) := by
  have o := ord_mem V.omega_ord w
  apply (ord_compare (ordinal_succ_native (ord_mem o s)) (ordinal_succ_native o)).resolve_left
  intro h
  rcases (V.mem_succ _ _).mp (h _ (at_top _ _)) with l|rfl
  · exact IU16410.not_self V i (o.1 _ s _ l)
  exact IU16410.not_self V _ s

def spacedWords (V : ZFCModel.{0}) (d : V.obj) :=
  V.Map d V.omega V.omega ∧ ∀ i, V.mem i V.omega → V.app d i = V.empty ∨
    ∃ j, V.mem (V.succ j) i ∧ V.app d i = V.succ (V.app d j)

theorem spacedWords.bound (h : spacedWords V d) (w : V.mem n V.omega) :
    V.app d n = V.empty ∨ V.mem (V.app d n) n := by
  obtain ⟨T,t⟩ := V.cut V.omega (push d (V.env V.empty))
    (fun q => ∃ k, V.atPair (q 1) (q 0) k ∧ k ≠ q 2 ∧ ¬V.mem k (q 0)) (by sets16410)
  have bad i (a : V.mem i V.omega) (b : ¬(V.app d i = V.empty ∨ V.mem (V.app d i) i)) :=
    (t _).mpr ⟨a,_,(h.1.2 _ a).2,fun e => b (.inl e),fun e => b (.inr e)⟩
  by_contra no
  obtain ⟨i,b,l⟩ := V.laws.foundation _ (nonempty_set (bad _ w no))
  obtain ⟨a,k,g,e,f⟩ := (t _).mp b
  rcases h.2 _ a with m|⟨j,u,m⟩
  · exact e ((map_at h.1 g).symm.trans m)
  have o := ord_mem V.omega_ord a
  have q := o.1 _ u _ (at_top _ _)
  have jw := V.omega_ord.1 _ a _ q
  have v := Classical.byContradiction (fun z => l _ q (bad _ jw z))
  change V.atPair d i k at g
  apply f
  rw [← map_at h.1 g,m]
  have s : V.mem (V.app d j) (V.succ j) := by
    rcases v with p|p
    · rw [p]
      exact zeroBeforeTick jw
    exact below_top p
  rcases (V.mem_succ _ _).mp s with c|c
  · exact o.1 _ u _ (pairTick jw c)
  rwa [c]

end IU13B2.Dyadic.InternalTree.Loom
