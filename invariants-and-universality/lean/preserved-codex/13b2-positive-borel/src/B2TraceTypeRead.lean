import B2TraceTypeSet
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


def nextSymbol (G : SharpEMDecoder V) (c : V.obj) :=
  V.mem c G.C ∧ ∀ {U E D H κ X δ α N ν W R z},
    sharpEMTicketFrame V V.empty U G.C E D →
      V.isTrans U → V.mem V.empty U → replyReads G H δ X κ α U D N →
      V.Map z V.omega (V.app H κ) → rowParams G ν W R z →
      (V.atPair N c z ↔ nextIn G U α X δ ν W R)

theorem nextSymbol.existsCode (G : SharpEMDecoder V) : ∃ c, nextSymbol G c :=
  nextIn.symbol G

theorem enduringTests.below (p : enduringTests V δ H B T X c P)
    (s : levels V δ H) (o : V.Ordinal δ)
    (m : namedClipping G H δ X B T κ Y) (k : V.mem κ δ) (q : V.mem c G.C)
    (d : V.mem ν κ) (y : V.atPair P ν z) : V.atPair Y c z := by
  obtain ⟨_,_,g,r⟩ := (p.2 _ _).mp y
  exact (m _ _).mpr ⟨q,fixedMapUp (s.mono o (below_top k) d) g,r κ k ((ord_mem o k).1 _ d)⟩

theorem enduringTests.accept
    (p : enduringTests V δ H (V.app W τ) T X c P)
    (s : levels V δ H) (l : Inaccessible V δ) (base : playBase G δ X τ W A)
    (r : playRow V G.C A (V.app W τ) β b U D T)
    (sym : nextSymbol G c)
    (zm : V.Map z V.omega (V.app H ν)) (q : rowParams G κ J N z)
    (d : V.mem ν δ) (a : nextIn G U β X δ κ J N) : V.atPair P ν z := by
  have x := rank_map_mem l s (rank_omega_mem l s) (column_level s d) zm
  have b₀ := rank_limit_closed_ordered s l.1.1 (inaccessible_no_last_rank l)
    (s.ordinals l.1.1 (at_top _ _) _ d) x
  obtain ⟨_,diag,ex⟩ := base.expose l s r
  obtain ⟨_,fr⟩ := r.truth
  have tr : V.isTrans U := by
    obtain ⟨_,y,rfl⟩ := r.localRank
    exact y.trans r.height (at_top _ _)
  have e := diag.contains _ (s.ordinals l.1.1 (at_top _ _) _ (l.1.1.1 _ l.2.1 _ V.laws.infinity.1.1))
  refine (p.2 _ _).mpr ⟨b₀,d,zm,?_⟩
  intro μ k sub
  obtain ⟨Y,_,clip⟩ := diag.clip k (V.app W τ) T
  have m : V.Map z V.omega (V.app H μ) := by
    rcases l.1.1.2.2 _ _ d k with rfl|w|w
    · exact zm
    · exact fixedMapUp (s.mono l.1.1 (below_top k) w) zm
    exact (not_self (sub _ w)).elim
  exact ((clip _ _).mp ((sym.2 fr tr e (ex _ _ k clip) m q).mpr a)).2.2

end IU13B2.Dyadic.InternalTree.Loom
