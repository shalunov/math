import B2WideElementary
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



theorem wideReverse (r : ∀ H, Closed V n X Y A B H → V.atPair H D E) :
    ∀ H, Closed V n Y X B A H → V.atPair H E D := by
  intro H h
  obtain ⟨F,q⟩ := IU13B1.Large.Emb.Eval.reverse_graph V H
  apply (q _ _).mp
  apply r
  constructor
  · intro i j a b x y v
    exact (q _ _).mpr (h.atoms _ _ a b _ _ (v.imp And.symm And.symm))
  · intro x y v p q' a b
    exact (q _ _).mpr (h.neg _ _ ((q _ _).mp v) _ _ b a)
  · intro x y p u v w d b c e
    exact (q _ _).mpr (h.conj _ _ _ _ ((q _ _).mp v) ((q _ _).mp w) _ _ e c)
  intro i a x y v p q' s' t
  exact (q _ _).mpr (h.some _ a _ _ ((q _ _).mp v) _ _ t s')

theorem wideCancel (s' : Elementary V X T f) (p : Elementary V Y T π)
    (w : V.Map i X Y) (v : ∀ z, V.mem z X → V.app π (V.app i z) = V.app f z) :
    Elementary V X Y i := by
  refine ⟨w,?_,?_⟩
  · intro a b x y e
    exact s'.2.1 _ _ x y ((v _ x).symm.trans ((congrArg (V.app π) e).trans (v _ y)))
  intro n nw A B a b D E lt u z c d eq
  obtain ⟨C,l⟩ := V.map_space n T
  obtain ⟨F,q,r⟩ := least_closed_factors a l b lt
  have m := (b _).mp d
  obtain ⟨y,t,e⟩ := actual_seed_pull_function m p.1
  have yz k h := seed_pull_function_read m p.1 t e (x:=k) h
  have uy k (h : V.mem k n) : V.app y k = V.app f (V.app u k) := by
    rw [yz _ h,eq _ h,v _ (((a _).mp c).2 _ h).1]
  exact (s'.2.2 _ nw _ _ a l _ _ q _ _ c ((l _).mpr t) uy).trans
    (p.2.2 _ nw _ _ b l _ _ (wideReverse r) _ _ d ((l _).mpr t) yz).symm


end IU13B2.Dyadic.InternalTree.Loom
