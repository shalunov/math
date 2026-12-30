import B2ShiftPlanTransfer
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


def followsPlan (V : ZFCModel.{0}) (P T E f x y : V.obj) :=
  V.mem y P ∧ V.atPair E x y ∧ (V.mem x T → V.atPair f x y)

def finiteRun (V : ZFCModel.{0}) (P T E f x y : V.obj) :=
  ∃ n u, V.mem n V.omega ∧ V.Map u (V.succ (V.succ n)) P ∧ V.atPair u V.empty x ∧
    V.atPair u (V.succ n) y ∧ ∀ i, V.mem i (V.succ n) →
      ∀ z t, V.atPair u i z → V.atPair u (V.succ i) t → followsPlan V P T E f z t

theorem openPlan.run (p : openPlan V P T E z G₁ K F A f)
    (g : V.mem x G₁) (r : finiteRun V P T E f x y) :
    V.mem y G₁ ∧ V.mem (V.app F y) (V.app F x) := by
  obtain ⟨n,u,nw,m,a,b,t⟩ := r
  have s := ordinal_succ_native (ord_mem V.omega_ord nw)
  have h := V.laws.infinity.1.2 _ nw
  obtain ⟨D,d⟩ := V.cut (V.succ n) (push u (push G₁ (push F (V.env (V.app F x)))))
    (fun s => ¬ ∀ i z, i = V.succ (s 0) → V.atPair (s 1) i z →
      V.mem z (s 2) ∧ ∃ k, V.atPair (s 3) z k ∧ V.mem k (s 4)) (by sets16410)
  change ∀ i, V.mem i D ↔ V.mem i (V.succ n) ∧
    ¬∀ j z, j = V.succ i → V.atPair u j z → V.mem z G₁ ∧ ∃ k, V.atPair F z k ∧ V.mem k (V.app F x) at d
  by_contra no
  have k : V.mem n D := by
    apply (d _).mpr
    refine ⟨at_top _ _,fun q => ?_⟩
    obtain ⟨l,_,z₁,r₁⟩ := q _ _ rfl b
    exact no ⟨l,(map_at p.ranks z₁).symm ▸ r₁⟩
  obtain ⟨i,w,j⟩ := V.laws.foundation _ (nonempty_set k)
  obtain ⟨q,l⟩ := (d _).mp w
  apply l
  rintro _ y₀ rfl e
  have c := (m.2 _ (below_top q)).2
  obtain ⟨l₁,l₂,l₃⟩ := t _ q _ _ c e
  obtain ⟨d₁,d₂⟩ : V.mem (V.app u i) G₁ ∧
      (V.app u i = x ∨ V.mem (V.app F (V.app u i)) (V.app F x)) := by
    rcases omega_split (V.omega_ord.1 _ h _ q) with rfl|⟨i',_,rfl⟩
    · rw [map_at m a]
      exact ⟨g,.inl rfl⟩
    have w₁ := at_top V i'
    have v := Classical.byContradiction (fun v => j _ w₁ ((d _).mpr ⟨s.1 _ q _ w₁,v⟩))
    obtain ⟨v₁,_,v₂,v₃⟩ := v _ _ rfl c
    exact ⟨v₁,.inr ((map_at p.ranks v₂).symm ▸ v₃)⟩
  obtain ⟨m₁,m₂⟩ := p.follow d₁ l₁ l₂ l₃
  refine ⟨m₁,_,(p.ranks.2 _ m₁).2,?_⟩
  rcases d₂ with e'|e'
  · rwa [e'] at m₂
  exact p.bound.2.1 _ (p.ranks.2 _ g).1 _ e' _ m₂

end IU13B2.Dyadic.InternalTree.Loom
