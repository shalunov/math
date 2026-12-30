import B2RetainedDiagonal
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

def intervalStock (ι : Inclusion V N₀) (L B D : V.obj) (P W Q₀ : N₀.obj) :=
  (∀ x c, N₀.atPair W x c → N₀.mem x (ι.j B)) ∧
    ∀ i c, V.mem i B → N₀.Map c (ι.j (V.app L i)) Q₀ →
      (N₀.atPair W (ι.j i) c ↔ N₀.atPair P (ι.j i) c ∧ seesInterval ι (V.app L i) (V.app D i) c)

theorem intervalStock.make (ι : Inclusion V N₀) (P Q₀ : N₀.obj) (L : V.obj)
    (sched : V.Map D B U) :
    ∃ W, intervalStock ι L B D P W Q₀ := by
  obtain ⟨W,s⟩ := N₀.cut P (push (ι.j B) (N₀.env (ι.j D)))
    (fun s => ∃ i c b, s 0 = N₀.ordered i c ∧ N₀.mem i (s 1) ∧ N₀.atPair (s 2) i b ∧
      ∀ x, N₀.mem x b → ∃ y, N₀.atPair c y x) (by sets16410)
  change ∀ t, N₀.mem t W ↔ N₀.mem t P ∧ ∃ i c b, t = N₀.ordered i c ∧ N₀.mem i (ι.j B) ∧
    N₀.atPair (ι.j D) i b ∧ ∀ x, N₀.mem x b → ∃ y, N₀.atPair c y x at s
  refine ⟨W,?_,?_⟩
  · intro x c u
    obtain ⟨_,_,_,_,e,m,_⟩ := (s _).mp u
    exact (ordered_inj e).1.symm ▸ m
  intro i c v m
  constructor
  · intro u
    obtain ⟨p,_,_,_,e,_,q,y⟩ := (s _).mp u
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    rw [← map_at (lift_map ι sched) q,lift_app ι sched v] at y
    refine ⟨p,?_⟩
    intro a t
    obtain ⟨x,z⟩ := y _ ((ι.mem _ _).mpr t)
    exact ⟨x,(pair_domain m z).1,map_at m z⟩
  rintro ⟨p,h⟩
  refine (s _).mpr ⟨p,_,_,_,rfl,(ι.mem _ _).mpr v,(ι.graph _ _ _).mpr (sched.2 _ v).2,?_⟩
  intro x y
  obtain ⟨a,w,rfl⟩ := (ι.members _ _).mp y
  obtain ⟨z,u,t⟩ := h _ w
  exact ⟨z,by rw [← t]; exact (m.2 _ u).2⟩

end IU13B2.Dyadic.InternalTree.Loom
