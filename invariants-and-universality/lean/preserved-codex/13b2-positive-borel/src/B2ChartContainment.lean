import B2ChartCountGraphs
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


theorem chartSmall.map (h : chartSmall V X) (c : Count V D) (s : V.sub D X)
    (m : V.Map f D Y) (u : V.sub Y X) : V.mem f X := by
  refine h.graph c s ?_ (fun _ _ _ p q => (map_at m p).symm.trans (map_at m q))
  intro t a
  obtain ⟨i,r,rfl⟩ := m.1 _ a
  exact ⟨i,_,r,u _ (m.2 _ r).1,rfl⟩

theorem chartSmall.contains (h : chartSmall V X) (t : V.isTrans T)
    (c : Count V T) : V.sub T X ∧ V.mem T X := by
  obtain ⟨D,d⟩ := V.cut T (V.env X) (fun s => ¬ V.mem (s 0) (s 1)) (by sets16410)
  change ∀ y, V.mem y D ↔ V.mem y T ∧ ¬ V.mem y X at d
  have u : V.sub T X := by
    intro y z
    by_contra w
    have b := (d y).mpr ⟨z,w⟩
    obtain ⟨x,a,l⟩ := V.laws.foundation D (fun e => V.laws.empty_spec _ (e ▸ b))
    obtain ⟨v,m⟩ := (d _).mp a
    apply m
    refine h x (chartCount.subset c (t _ v)) ?_
    intro p q
    by_contra j
    exact l p q ((d _).mpr ⟨t _ v _ q,j⟩)
  exact ⟨u,h _ c u⟩

theorem chartSmall.attempt (h : chartSmall V X) (t : V.isTrans X)
    (wx : V.mem V.omega X) (ct : Count V T) (sub : V.sub T X) (e : chartEnum V L T E)
    (o : ActualAttemptNode V V.omega V.empty I E J π X y) :
    V.mem y X := by
  obtain ⟨n,p,g,d,rfl,rfl,nw,_,l,_,_,_,u,w,r,_⟩ := o
  have z : Count V V.omega := V.refl_bound _
  have ωx := t _ wx
  have lt : V.sub n V.omega := V.omega_ord.1 _ nw
  have px := h.map (chartCount.subset z lt) (fun _ a => ωx _ (lt _ a)) l.map ωx
  refine h.ordered (ωx _ nw) (h.ordered px (h.graph z ωx ?_ u))
  intro a b
  obtain ⟨i,σ,rfl⟩ := w _ b
  obtain ⟨j,D,ij,dm,m⟩ := r i σ b
  have iw := e.index _ _ ij
  have eq := map_at e.1.choose_spec ij
  have k := (e.2 _ iw).2.1
  rw [eq] at k
  have v : V.sub D T := by
    intro x l
    obtain ⟨a,_,j₁⟩ := (dm _).mp l
    exact (e.2 _ iw).1 _ (pair_domain k j₁).2
  exact ⟨i,σ,iw,h.map (chartCount.subset ct v) (fun _ a => sub _ (v _ a))
    m.1.map (fun _ a => a),rfl⟩


end IU13B2.Dyadic.InternalTree.Loom
