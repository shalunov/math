import B2ChartRanges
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


def chartSmall (V : ZFCModel.{0}) (X : V.obj) :=
  ∀ b, Count V b → V.sub b X → V.mem b X

theorem chartSmall.fromSeed (r : chartRanges V X) (a : V.isTrans X)
    (c : seedClosed V κ X) (o : V.Ordinal κ) (w : V.mem V.omega κ) :
    V.mem V.omega X ∧ chartSmall V X := by
  let n := V.succ V.empty
  have nz := (V.mem_succ V.empty V.empty).mpr (.inr rfl)
  have nw := V.laws.infinity.1.2 _ V.laws.infinity.1.1
  obtain ⟨D,d⟩ := V.map_space n κ
  obtain ⟨s,l⟩ := c _ _ nw d
  obtain ⟨p,q,e⟩ := IU1796.History.constant_graph n w
  have m := s _ ((d _).mpr q)
  have wx := Emb.edge_mem a m (q.2 _ nz).2
  rw [e _ nz] at wx
  refine ⟨wx,?_⟩
  intro b h sub
  by_cases u : ∃ y, V.mem y b
  · obtain ⟨f,hf,inj⟩ := h
    obtain ⟨R,z⟩ := V.relate b D (push f (V.env V.empty))
      (fun s => ∃ y, V.atPair (s 2) (s 0) y ∧ V.atPair (s 1) (s 3) y) (by sets16410)
    change V.Rel b D R (fun x m => ∃ y, V.atPair f x y ∧ V.atPair m V.empty y) at z
    obtain ⟨g,gm,t⟩ := select z (by
      intro x v
      obtain ⟨y,ym,k⟩ := IU1796.History.constant_graph n (o.1 _ w _ (hf.2 _ v).1)
      exact ⟨_,(d _).mpr ym,_,(hf.2 _ v).2,by rw [← k _ nz]; exact (ym.2 _ nz).2⟩)
    have j : V.InjOn g b := by
      intro x y hx hy eq
      obtain ⟨v,v₀,v₁⟩ := t x hx
      obtain ⟨z,z₀,z₁⟩ := t y hy
      rw [← eq] at z₁
      have mm := (d _).mp (gm.2 _ hx).1
      exact inj _ _ hx hy ((map_at hf v₀).trans ((map_at mm v₁).symm.trans
        ((map_at mm z₁).trans (map_at hf z₀).symm)))
    obtain ⟨p,pm,onto⟩ := V.onto_of_small ⟨g,gm,j⟩ u
    have px := l p ⟨pm.1,fun i z => ⟨sub _ (pm.2 _ z).1,(pm.2 _ z).2⟩⟩
    obtain ⟨B,bx,br⟩ := r _ px
    suffices B = b from this ▸ bx
    apply V.laws.ext
    intro y
    constructor
    · intro z
      have t := a _ bx _ z
      obtain ⟨k,kx,k₁⟩ := (br _ t).mp z
      exact (pair_domain pm ((graphIn_iff a px kx t).mp k₁)).2
    intro z
    obtain ⟨i,h,rfl⟩ := onto _ z
    exact (br _ (sub _ z)).mpr ⟨i,s _ h,(graphIn_iff a px (s _ h) (sub _ z)).mpr (pm.2 _ h).2⟩
  have eq := V.laws.ext b V.empty (fun y => ⟨fun p => (u ⟨y,p⟩).elim,
    fun p => (V.laws.empty_spec _ p).elim⟩)
  rw [eq]
  exact a _ wx _ V.laws.infinity.1.1


end IU13B2.Dyadic.InternalTree.Loom
