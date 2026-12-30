import B2ExtendTestFront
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


theorem pairedRelation.graph (s : codes V n X U) (t : codes V n Y W) :
    ∃ H, foldLeast V n X Y U W H := by
  have form (n a b c d e : Nat) : V.D (fun r => ClosedTable V (r n) (r a) (r b) (r c) (r d) (r e)) := by
    obtain ⟨f,p⟩ := table_form n a b c d e
    exact ⟨f,p V⟩
  obtain ⟨H,r⟩ := V.relate (V.power U) (V.power W) (push n (push X (push Y (push U (V.env W)))))
    (fun r => ∀ Z, ClosedTable V (r 2) (r 3) (r 4) (r 5) (r 6) Z → V.atPair Z (r 0) (r 1))
    (by apply ZFCModel.D.every; apply ZFCModel.D.imp; apply form; apply ZFCModel.D.atPair)
  change V.Rel (V.power U) (V.power W) H (fun D E =>
    ∀ Z, ClosedTable V n X Y U W Z → V.atPair Z D E) at r
  refine ⟨H,fun D E => ⟨?_,?_⟩⟩
  · intro q
    obtain ⟨x,y,a,b,c⟩ := r.1 _ q
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) c
    exact ⟨(V.laws.power_spec _ _).mp a,(V.laws.power_spec _ _).mp b,
      fun Z z => (r.2 _ _ a b).mp q _ ((table_closed s t).mpr z)⟩
  rintro ⟨a,b,c⟩
  exact (r.2 _ _ ((V.laws.power_spec _ _).mpr a) ((V.laws.power_spec _ _).mpr b)).mpr
    (fun _ z => c _ ((table_closed s t).mp z))

theorem foldLeast.algebra (r : foldLeast V n X Y U W H) (s : codes V n X U)
    (t : codes V n Y W) : IU13B1.Large.Closed V n X Y U W H := by
  constructor
  · rintro i j a b D E h
    refine (r _ _).mpr ⟨?_,?_,fun _ w => w.atoms _ _ a b _ _ h⟩
    · rcases h with ⟨l,_⟩|⟨l,_⟩ <;> exact fun _ e => ((l _).mp e).1
    rcases h with ⟨_,l⟩|⟨_,l⟩ <;> exact fun _ e => ((l _).mp e).1
  · intro D E z P Q l m
    exact (r _ _).mpr ⟨fun _ e => ((l _).mp e).1,fun _ e => ((m _).mp e).1,
      fun _ w => w.neg _ _ (((r _ _).mp z).2.2 _ w) _ _ l m⟩
  · intro D E P Q z y L R l m
    obtain ⟨a,b,c⟩ := (r _ _).mp z
    exact (r _ _).mpr ⟨fun _ e => a _ ((l _).mp e).1,fun _ e => b _ ((m _).mp e).1,
      fun _ w => w.conj _ _ _ _ (c _ w) (((r _ _).mp y).2.2 _ w) _ _ l m⟩
  intro i a D E z P Q l m
  exact (r _ _).mpr ⟨fun _ e => (s _).mpr ((l _).mp e).choose_spec.2.1,
    fun _ e => (t _).mpr ((m _).mp e).choose_spec.2.1,
    fun _ w => w.some _ a _ _ (((r _ _).mp z).2.2 _ w) _ _ l m⟩

end IU13B2.Dyadic.InternalTree.Loom
