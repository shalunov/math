import B2TallHeight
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


theorem innerTables.rankAtCard (h : uncountableHeight V η) (v : levels V η H) :
    innerTables V (V.app H η) := by
  intro n w A a
  obtain ⟨U,c⟩ := V.map_space n A
  obtain ⟨P,p⟩ := V.cartesian n A
  refine ⟨U,rank_subset_mem v ((h.row v).power ((h.row v).product w a p)) ?_,
    fun s _ => c s⟩
  intro f t
  apply (V.laws.power_spec _ _).mpr
  intro z b
  have m := (c _).mp t
  obtain ⟨x,l,rfl⟩ := m.1 _ b
  exact (product_entry p _ _).mpr ⟨l,(m.2 _ l).1⟩

theorem foldTuples.rankAtCard (h : uncountableHeight V η) (v : levels V η L)
    (a : V.mem A (V.app L η)) (m : V.mem n (V.app L η)) :
    ∃ U, V.mem U (V.app L η) ∧ codes V n A U := by
  have tx := v.trans h.1.1 (at_top _ _)
  obtain ⟨U,u,t⟩ := innerTables.rankAtCard h v _ m _ a
  exact ⟨U,u,fun _ => ⟨fun z => (t _ (tx _ u _ z)).mp z,
    fun f => (t _ ((h.row v).function m a f)).mpr f⟩⟩

theorem foldLeast.buildAtCard (h : uncountableHeight V η) (v : levels V η L)
    (u : V.mem U (V.app L η)) (w : V.mem W (V.app L η))
    (s : codes V n A U) (t : codes V n B W) :
    ∃ H, V.mem H (V.app L η) ∧ foldLeast V n A B U W H := by
  have form (n a b c d e : Nat) : V.D (fun r => ClosedTable V (r n) (r a) (r b) (r c) (r d) (r e)) := by
    obtain ⟨f,p⟩ := table_form n a b c d e
    exact ⟨f,p V⟩
  obtain ⟨H,r⟩ := V.relate (V.power U) (V.power W) (push n (push A (push B (push U (V.env W)))))
    (fun r => ∀ Z, ClosedTable V (r 2) (r 3) (r 4) (r 5) (r 6) Z → V.atPair Z (r 0) (r 1))
    (by apply ZFCModel.D.every; apply ZFCModel.D.imp; apply form; apply ZFCModel.D.atPair)
  change V.Rel (V.power U) (V.power W) H (fun D E =>
    ∀ Z, ClosedTable V n A B U W Z → V.atPair Z D E) at r
  obtain ⟨P,o⟩ := V.cartesian (V.power U) (V.power W)
  refine ⟨H,rank_subset_mem v ((h.row v).product ((h.row v).power u) ((h.row v).power w) o) ?_,?_⟩
  · intro x g
    obtain ⟨a,b,c,d,rfl⟩ := r.1 _ g
    exact (product_entry o _ _).mpr ⟨c,d⟩
  intro D E
  constructor
  · intro q
    obtain ⟨x,y,a,b,c⟩ := r.1 _ q
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) c
    exact ⟨(V.laws.power_spec _ _).mp a,(V.laws.power_spec _ _).mp b,
      fun Z z => (r.2 _ _ a b).mp q _ ((table_closed s t).mpr z)⟩
  rintro ⟨a,b,c⟩
  exact (r.2 _ _ ((V.laws.power_spec _ _).mpr a) ((V.laws.power_spec _ _).mpr b)).mpr
    (fun _ z => c _ ((table_closed s t).mp z))

theorem foldTruth.regularAtCard (h : uncountableHeight V η) (v : levels V η H)
    (l : rowLimit V θ L) (wθ : V.mem V.omega θ) (bθ : V.sub (V.app L θ) (V.app H η))
    (a : V.mem A (V.app L θ)) (b : V.mem B (V.app L θ)) (e : Elementary V A B j) :
    foldTruth V (V.app L θ) V.omega A B j := by
  have tx := l.levelsOk.trans l.ord (at_top _ _)
  refine ⟨e.1,(foldInj.iff e.1).mpr e.2.1,?_⟩
  intro n p
  have m := tx _ (l.levelsOk.ordinals l.ord (at_top _ _) _ wθ) _ p
  obtain ⟨U,_,s⟩ := foldTuples.rankAtCard h v (bθ _ a) (bθ _ m)
  obtain ⟨W,_,t⟩ := foldTuples.rankAtCard h v (bθ _ b) (bθ _ m)
  have u := l.space m a s
  have w := l.space m b t
  obtain ⟨_,_,f₀⟩ := foldLeast.buildAtCard h v (bθ _ u) (bθ _ w) s t
  obtain ⟨P,y,r⟩ := f₀.restrict l u w
  refine ⟨U,u,W,w,P,y,fun _ _ => s _,fun _ _ => t _,
    r.closed s t (innerRules.rank l.levelsOk) tx m (fun _ q _ R₀ => rank_subset_mem l.levelsOk q R₀) u w,?_⟩
  intro D E z f g q l d
  apply e.2.2 _ p _ _ s t _ _ ((r _ _).mp z).2.2 _ _ g l
  intro i a₁
  obtain ⟨x,x₁,y,y₁,k⟩ := d _ a₁
  rw [map_at ((s _).mp g) x₁,map_at e.1 y₁,map_at ((t _).mp l) k]

end IU13B2.Dyadic.InternalTree.Loom
