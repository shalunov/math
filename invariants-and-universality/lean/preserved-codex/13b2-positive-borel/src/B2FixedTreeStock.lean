import B2FixedTreeCollapse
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

def fixedWords (V : ZFCModel.{0}) (X w : V.obj) :=
  ∀ k, V.mem k X → ∃ B, V.mem B X ∧
    ∀ t, V.mem t X → (V.mem t B ↔ ∃ n, V.mem n w ∧ V.Map t n k)

theorem fixedWords.rank (h : Inaccessible V η) (v : levels V η H) :
    fixedWords V (V.app H η) V.omega := by
  intro k u
  obtain ⟨T,t⟩ := V.cartesian V.omega k
  obtain ⟨B,b⟩ := V.cut (V.power T) (push V.omega (V.env k))
    (fun s => ∃ n, V.mem n (s 1) ∧ LevyGraph V (s 0) n (s 2)) (by unfold LevyGraph; sets16410)
  change ∀ g, V.mem g B ↔ V.mem g (V.power T) ∧ ∃ n, V.mem n V.omega ∧ LevyGraph V g n k at b
  have z := rank_power_mem h v (column_product h v (rank_omega_mem h v) u t)
  refine ⟨B,rank_subset_mem v z (fun _ q => ((b _).mp q).1),?_⟩
  intro g _
  rw [b]
  constructor
  · rintro ⟨_,n,w,r⟩
    exact ⟨_,w,r.map⟩
  rintro ⟨n,w,r⟩
  exact ⟨tuplesBelow t r w,_,w,LevyGraph.of_map r⟩

theorem fixedWords.move (p : fixedWords V X V.omega) (e : Elementary V X Y j)
    (a : V.isTrans X) (b : V.isTrans Y) (x : V.mem V.omega X) :
    fixedWords V Y V.omega := by
  have t : relativeTicket V (fun X s => fixedWords V X (s 0)) := by
    unfold fixedWords
    repeat' first | apply relativeTicket.each | apply relativeTicket.some | apply relativeTicket.iff |
      apply relativeTicket.mem | apply relativeTicket.hit | apply relativeTicket.map
  have y : fixedWords V Y (V.app j V.omega) :=
    (t.move (s:=fun _ => V.omega) e a b 1 x (fun _ _ => x)).mp p
  rwa [(actual_selected_omega_fixed e a b x).1] at y

theorem fixedWords.stock (h : fixedWords V A V.omega)
    (a : localMove V δ W H κ ℓ θ R Y j A) (u : chartLists V A) (w : V.mem κ A) :
    V.mem a.K A := by
  obtain ⟨B,b,e⟩ := h κ w
  suffices B = a.K from this ▸ b
  apply V.laws.ext
  intro y
  rw [a.edge.tuples]
  constructor
  · intro s
    exact (e _ (u.trans _ b _ s)).mp s
  rintro ⟨n,i,m⟩
  exact (e _ (u.tuple i (fixedMapUp (u.trans _ w) m))).mpr ⟨_,i,m⟩

end IU13B2.Dyadic.InternalTree.Loom
