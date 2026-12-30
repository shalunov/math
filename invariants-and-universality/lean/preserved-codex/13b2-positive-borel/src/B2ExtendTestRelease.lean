import B2ExtendTestMatching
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


def tailAgrees (V : ZFCModel.{0}) (m k s t : V.obj) :=
  ∀ i y, V.mem i m → ¬V.mem i k → V.atPair s i y → V.atPair t i y

theorem tailAgrees.iff (s : V.Map x m X) (t : V.Map y m X) :
    tailAgrees V m k x y ↔ ∀ i, V.mem i m → ¬V.mem i k → V.app x i = V.app y i := by
  constructor
  · intro e i a b
    exact (map_at t (e _ _ a b (s.2 _ a).2)).symm
  intro e i z a b g
  rw [← map_at s g,e _ a b]
  exact (t.2 _ a).2

def released (V : ZFCModel.{0}) (m k U D x : V.obj) :=
  ∃ y, V.mem y U ∧ V.mem y D ∧ tailAgrees V m k x y

theorem released.zero (u : codes V m X U) (a : V.mem x U) :
    V.mem x D ↔ released V m V.empty U D x := by
  refine ⟨fun s => ⟨_,a,s,fun _ _ _ _ v => v⟩,?_⟩
  rintro ⟨y,b,c,h⟩
  have p := (u _).mp a
  have q := (u _).mp b
  rwa [V.map_ext p q (fun _ i => (tailAgrees.iff p q).mp h _ i (V.laws.empty_spec _))]

theorem released.more (u : codes V m X U) (a : V.mem x U) (l : V.mem k m) :
    (∃ z, released V m k U D z ∧ IU13B1.Large.column V m X x z k) ↔
      released V m (V.succ k) U D x := by
  have p := (u _).mp a
  constructor
  · rintro ⟨z,⟨y,b,c,h⟩,_,t,w⟩
    have q := (u _).mp b
    refine ⟨_,b,c,(tailAgrees.iff p q).mpr ?_⟩
    intro i e r
    rw [V.mem_succ,not_or] at r
    exact (w _ e r.2).trans ((tailAgrees.iff t q).mp h _ e r.1)
  rintro ⟨y,b,c,h⟩
  have q := (u _).mp b
  obtain ⟨z,t,w,d⟩ := Emb.change_at (a:=k) p (q.2 _ l).1
  refine ⟨_,⟨_,b,c,(tailAgrees.iff t q).mpr ?_⟩,p,t,w⟩
  intro i e r
  by_cases eq : i = k
  · subst i; exact d l
  exact (w _ e eq).symm.trans ((tailAgrees.iff p q).mp h _ e
    (fun g => ((V.mem_succ _ _).mp g).elim r eq))

end IU13B2.Dyadic.InternalTree.Loom
