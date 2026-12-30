import B2FixedTreeCoding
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

theorem localMove.pointBound (a : localMove V δ W H κ ℓ θ R Y j A)
    (v : levels V μ H') (h : Inaccessible V μ) (km : V.mem κ μ)
    (B₀ : V.mem B (V.app H' μ)) (ba : V.mem B A) (p : V.Product μ a.I P) :
    V.AtMost (V.app a.f B) P := by
  have ku := tuplesLow v h km (fun x t => (a.edge.tuples _).mp t)
  obtain ⟨G',W',g,u⟩ := actual_short_representatives (V:=V) (κ:=a.K) (A:=B)
    (E₁:=a.E₁) (Λ:=a.I)
  have c : fixedReps a B G' W' := ⟨g,u,ba⟩
  obtain ⟨q,m,o,_⟩ := c.quotient
  obtain ⟨D,d⟩ := V.cartesian a.K B
  have s : V.sub G' (V.power D) := by
    intro f w
    obtain ⟨_,i,y⟩ := (g f).mp w
    apply (V.laws.power_spec _ _).mpr
    intro t z
    obtain ⟨x,b,rfl⟩ := y.map.1 t z
    exact (product_entry d _ _).mpr ⟨i _ b,(y.map.2 _ b).1⟩
  have gx := rank_subset_mem v (rank_power_mem h v (column_product h v ku B₀ d)) s
  obtain ⟨α,r,l⟩ := rank_member_small h v gx
  obtain ⟨Z,z⟩ := V.cartesian G' a.I
  have ws : V.sub W' Z := by
    intro x w
    obtain ⟨f,s,_,_,t,b,_,_,_,rfl⟩ := (u _).mp w
    exact (product_entry z _ _).mpr ⟨t,b⟩
  exact V.trans (fixedBoundOnto m o) (V.trans (sub_bound ws)
    (product_bound z p (V.trans l (sub_bound (h.1.1.1 _ r))) (V.refl_bound _)))

theorem localMove.labelImage (a : localMove V δ W H κ ℓ θ R Y j A)
    (ka : V.mem κ A) (base : chartBase V A) (k : V.mem a.K A) :
    V.sub a.I (V.app a.f a.K) := by
  have t : relativeTicket V (fun X s => ∀ n, V.mem n (s 0) →
      ∀ g, V.mem g X → V.Map g n (s 1) → V.mem g (s 2)) := by
    apply relativeTicket.inside
    apply relativeTicket.each
    apply relativeTicket.imp
    · apply relativeTicket.map
    apply relativeTicket.mem
  let s := push V.omega (push κ (fun _ => a.K))
  have ok : ∀ i, V.mem (s i) A := by
    rintro (_|_|i)
    · exact base.omega
    · exact ka
    exact k
  have p : ∀ n, V.mem n (V.app a.f V.omega) → ∀ g, V.mem g a.T →
      V.Map g n (V.app a.f κ) → V.mem g (V.app a.f a.K) :=
    (t.move (s:=s) a.step a.before a.after 3 k (fun i _ => ok i)).mp
      (fun n w g _ m => (a.edge.tuples g).mpr ⟨n,w,m⟩)
  rw [(actual_selected_omega_fixed a.step a.before a.after base.omega).1] at p
  have u := base.lists a.before a.after a.step
  have l := (a.jumps ka).2.1
  intro x y
  obtain ⟨n,w,g⟩ := ((a.edge.labels _).mp y).1
  have m := fixedMapUp l g.map
  exact p n w x (u.tuple w (fixedMapUp (a.after _ (a.step.1.2 _ ka).1) m)) m

end IU13B2.Dyadic.InternalTree.Loom
