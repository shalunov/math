import B2OwnClubPrefix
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


theorem prefixWord.cases (h : prefixWord V κ V.empty x n z f)
    (w : V.mem n V.omega) (m : V.Map z n κ) (p : V.atPair f j y) :
    (j = V.empty ∧ y = x) ∨ ∃ i, j = V.succ i ∧ V.atPair z i y := by
  have a := (pair_domain h.map p).1
  rcases omega_split (V.omega_ord.1 _ (V.laws.infinity.1.2 _ w) _ a) with rfl|⟨i,_,rfl⟩
  · exact .inl ⟨rfl,(map_at h.map p).symm.trans (map_at h.map h.2.1)⟩
  have u : V.mem i n := by
    rcases (V.mem_succ _ _).mp a with e|e
    · exact (ord_mem V.omega_ord w).1 _ e _ (at_top _ _)
    rw [← e]
    exact at_top _ _
  exact .inr ⟨i,rfl,((map_at h.map (h.2.2 _ _ (m.2 _ u).2 _ rfl)).symm.trans
    (map_at h.map p)) ▸ (m.2 _ u).2⟩

theorem prefixWord.inject (h : prefixWord V κ V.empty x n z f)
    (u : prefixWord V κ V.empty y m Z f)
    (w : V.mem n V.omega) (v : V.mem m V.omega) (e : V.succ n = V.succ m)
    (a : V.Map z n κ) (b : V.Map Z m κ) : x = y ∧ z = Z := by
  obtain rfl := V.succ_inj w v e
  refine ⟨(map_at h.map h.2.1).symm.trans (map_at h.map u.2.1),V.map_ext a b ?_⟩
  exact fun _ p => (map_at h.map (h.2.2 _ _ (a.2 _ p).2 _ rfl)).symm.trans
    (map_at h.map (u.2.2 _ _ (b.2 _ p).2 _ rfl))

theorem prefixWord.digits (h : prefixWord V κ V.empty x n z f) (w : V.mem n V.omega)
    (p : digitWord V κ V.omega n z) (a : V.mem V.omega x) (r : shiftClosed V x)
    (u : ∀ t, V.mem t n → V.mem x (V.app z t)) :
    digitWord V κ V.omega (V.succ n) f := by
  constructor
  · refine ⟨h.map,?_⟩
    intro i j l m v
    rcases h.cases w p.1.1 (h.map.2 _ m).2 with ⟨rfl,_⟩|⟨b,rfl,t⟩
    · exact (V.laws.empty_spec _ v).elim
    have b' := (pair_domain p.1.1 t).1
    rw [← map_at p.1.1 t]
    rcases h.cases w p.1.1 (h.map.2 _ l).2 with ⟨_,c⟩|⟨d,rfl,s⟩
    · rw [c]
      exact u _ b'
    rw [← map_at p.1.1 s]
    apply p.1.2 _ _ (pair_domain p.1.1 s).1 b'
    rcases (V.mem_succ _ _).mp v with e|e
    · exact (ord_mem (ord_mem V.omega_ord w) b').1 _ e _ (at_top _ _)
    rw [← e]
    exact at_top _ _
  intro i j l
  rcases h.cases w p.1.1 l with ⟨_,rfl⟩|⟨_,_,t⟩
  · exact ⟨a,r⟩
  exact p.2 _ _ t

end IU13B2.Dyadic.InternalTree.Loom
