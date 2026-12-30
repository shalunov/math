import B2ChartAncestors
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


theorem chartPath.earlier (a : chartPath V V.omega V.empty I k n p)
    (d : chartTree V L I J U F) (u : V.atPair p i x) (v : V.atPair p j y)
    (xy : V.atPair I x y) : V.mem i j := by
  have g := a.2.2.1
  have s := (ord_mem V.omega_ord a.1).2.2 i j (pair_domain g u).1 (pair_domain g v).1
  rcases s with rfl|e|e
  · have eq := (map_at g u).symm.trans (map_at g v)
    subst y
    exact (IU16410.not_self V _ (d.forward _ _ xy)).elim
  · exact e
  have b := a.2.2.2.2.1 _ _ _ _ e v u
  exact (IU16410.not_self V _ (d.forward _ _ (d.trans _ _ _ xy b))).elim

theorem chartPath.before (a : chartPath V V.omega V.empty I k n p)
    (d : chartTree V L I J U F) (u : V.atPair p i x) (y : V.obj) (yx : V.atPair I y x) :
    ∃ j, V.mem j i ∧ V.atPair p j y := by
  have last := a.2.2.2.2.2
  have t : TreeStep V I y k := by
    rcases (last _).mpr ⟨_,u⟩ with rfl|t
    · exact .inr yx
    exact .inr (d.trans _ _ _ yx t)
  obtain ⟨j,r⟩ := (last _).mp t
  exact ⟨j,a.earlier d r u yx,r⟩

theorem chartPath.location (a : chartPath V V.omega V.empty I k n p)
    (b : chartPath V V.omega V.empty I ℓ m q)
    (d : chartTree V L I J U F) (u : V.atPair p i x) (v : V.atPair q j x) : i = j := by
  obtain ⟨D,t⟩ := V.cut V.omega (push p (V.env q)) (fun s =>
    ∃ i j, V.atPair (s 1) i (s 0) ∧ V.atPair (s 2) j (s 0) ∧ i ≠ j) (by sets16410)
  change ∀ y, V.mem y D ↔ V.mem y V.omega ∧
    ∃ i j, V.atPair p i y ∧ V.atPair q j y ∧ i ≠ j at t
  by_contra l
  have xd := (t _).mpr ⟨(pair_domain a.2.2.1 u).2,_,_,u,v,l⟩
  obtain ⟨y,yd,z⟩ := V.laws.foundation D (by
    intro e
    exact V.laws.empty_spec _ (e ▸ xd))
  obtain ⟨yw,i',j',s,r,ne⟩ := (t _).mp yd
  apply ne
  apply V.laws.ext
  intro h
  constructor
  · intro hi
    have c := a.2.2.1.2 _ ((ord_mem V.omega_ord a.1).1 _ (pair_domain a.2.2.1 s).1 _ hi)
    have e := a.2.2.2.2.1 _ _ _ _ hi c.2 s
    obtain ⟨l',lt,g⟩ := b.before d r _ e
    have eq : h = l' := by
      by_contra δ
      exact z _ (d.forward _ _ e) ((t _).mpr ⟨c.1,_,_,c.2,g,δ⟩)
    exact eq.symm ▸ lt
  intro hj
  have c := b.2.2.1.2 _ ((ord_mem V.omega_ord b.1).1 _ (pair_domain b.2.2.1 r).1 _ hj)
  have e := b.2.2.2.2.1 _ _ _ _ hj c.2 r
  obtain ⟨l',lt,g⟩ := a.before d s _ e
  have eq : l' = h := by
    by_contra δ
    exact z _ (d.forward _ _ e) ((t _).mpr ⟨c.1,_,_,g,c.2,δ⟩)
  exact eq ▸ lt


end IU13B2.Dyadic.InternalTree.Loom
