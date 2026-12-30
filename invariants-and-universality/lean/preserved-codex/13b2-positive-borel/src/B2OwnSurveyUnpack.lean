import B2OwnSurveySelect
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


def maskRead (V : ZFCModel.{0}) (w o m n P Q z a : V.obj) :=
  ∀ x, V.mem x a ↔ ∃ i y, x = V.ordered i y ∧
    ((V.mem i m ∧ ((V.atPair Q i n ∧ V.atPair P i y) ∨
      ∃ k, V.mem k n ∧ V.atPair Q i k ∧ V.atPair z k y)) ∨
    (V.mem i w ∧ ¬ V.mem i m ∧ y = o))

theorem maskRead.unique (a₁ : maskRead V w u m n P Q z a)
    (a₂ : maskRead V w u m n P Q z b) : a = b :=
  V.laws.ext _ _ fun x => (a₁ x).trans (a₂ x).symm

def paddedMap (V : ZFCModel.{0}) (m a : V.obj) :=
  ∀ i, V.mem i V.omega → ¬V.mem i m → V.app a i = V.empty

theorem maskSelect.read (f : maskSelect V m n P Q z a)
    (p : V.Map P m Y) (q : V.Map Q m (V.succ n)) (w : V.mem m V.omega)
    (u : V.Map a V.omega U) (d : paddedMap V m a) (g : V.Map z (V.succ n) J) :
    maskRead V V.omega V.empty m n P Q z a := by
  intro x
  constructor
  · intro h
    obtain ⟨i,k,rfl⟩ := u.1 _ h
    refine ⟨_,_,rfl,?_⟩
    by_cases l : V.mem i m
    · refine .inl ⟨l,?_⟩
      rcases f i l with ⟨a₀,e⟩|⟨v,e⟩
      · exact .inl ⟨a₀ ▸ (q.2 _ l).2,e.symm ▸ (p.2 _ l).2⟩
      exact .inr ⟨_,v,(q.2 _ l).2,e.symm ▸ (g.2 _ (below_top v)).2⟩
    exact .inr ⟨k,l,d i k l⟩
  rintro ⟨i,t,rfl,⟨k,⟨a₀,e⟩|⟨j,l,h,b⟩⟩|⟨k,l,rfl⟩⟩
  · have r := map_at q a₀
    have y := (f _ k).resolve_right (fun v => no_self_at _ (r ▸ v.1 : V.mem n n))
    exact (y.2.trans (map_at p e)) ▸ (u.2 _ (V.omega_ord.1 _ w _ k)).2
  · have r := map_at q h
    have y := (f _ k).resolve_left (fun v => no_self_at _ ((r.symm.trans v.1) ▸ l : V.mem n n))
    have a' := y.2.trans ((congrArg (V.app z) r).trans (map_at g b))
    exact a' ▸ (u.2 _ (V.omega_ord.1 _ w _ k)).2
  exact d _ k l ▸ (u.2 _ k).2

end IU13B2.Dyadic.InternalTree.Loom
