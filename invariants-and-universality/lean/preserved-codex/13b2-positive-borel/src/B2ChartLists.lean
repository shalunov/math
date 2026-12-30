import B2ChartInsert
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


structure chartLists (V : ZFCModel.{0}) (X : V.obj) : Prop where
  trans : V.isTrans X
  omega : V.mem V.omega X
  insert : chartInsert V X
  ranges : chartRanges V X

theorem chartBase.lists (s : chartBase V X) (a : V.isTrans X) (b : V.isTrans Y)
    (e : Elementary V X Y j) : chartLists V Y := by
  have w := s.omega
  exact ⟨b,(actual_selected_omega_fixed e a b w).1 ▸ (e.1.2 _ w).1,
    (e.transfer3 (chartInsert.form V) w w w).mp s.insert,s.ranges.down e w⟩

theorem chartLists.tuple (h : chartLists V X) (nw : V.mem n V.omega)
    (m : V.Map j n X) : V.mem j X :=
  chartFinite (h.trans _ h.omega) (h.insert.pairs h.trans h.omega)
    (fun _ _ => h.insert.value h.trans) _ nw _ m

theorem chartLists.table (h : chartLists V X) (nw : V.mem n V.omega)
    (m : V.Map p n Y) (d : V.sub f X)
    (full : ∀ i, V.mem i n → ∃ y, V.atPair f (V.app p i) y)
    (shape : ∀ t, V.mem t f → ∃ i y, V.mem i n ∧ t = V.ordered (V.app p i) y)
    (uniq : ∀ i x y, V.atPair f i x → V.atPair f i y → x = y) : V.mem f X := by
  obtain ⟨D,r⟩ := V.relate n X (push f (V.env p))
    (fun s => V.mem (s 1) (s 2) ∧ ∃ x y, V.atPair (s 3) (s 0) x ∧ s 1 = V.ordered x y)
    (by sets16410)
  change V.Rel n X D (fun i t => V.mem t f ∧ ∃ x y, V.atPair p i x ∧ t = V.ordered x y) at r
  obtain ⟨g,l,v⟩ := select r (by
    intro i w
    obtain ⟨y,u⟩ := full i w
    exact ⟨_,d _ u,u,_,y,(m.2 _ w).2,rfl⟩)
  have gx := h.tuple nw l
  obtain ⟨R,rx,t⟩ := h.ranges _ gx
  suffices R = f from this ▸ rx
  apply V.laws.ext
  intro x
  constructor
  · intro s
    have xx := h.trans _ rx _ s
    obtain ⟨i,ix,a⟩ := (t _ xx).mp s
    have u := (graphIn_iff h.trans gx ix xx).mp a
    exact map_at l u ▸ (v _ (pair_domain l u).1).1
  intro s
  obtain ⟨i,y,z,rfl⟩ := shape _ s
  obtain ⟨a,x,q,b,w⟩ := v _ z
  rw [← map_at m b] at w
  rw [w] at a
  have eq := uniq _ _ _ a s
  rw [eq] at w
  have e := (l.2 _ z).2
  rw [w] at e
  have ix := h.trans _ h.omega _ (V.omega_ord.1 _ nw _ z)
  exact (t _ (d _ s)).mpr ⟨i,ix,(graphIn_iff h.trans gx ix (d _ s)).mpr e⟩


end IU13B2.Dyadic.InternalTree.Loom
