import B2TransferRowCells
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


def testSide (V : ZFCModel.{0}) (U W H R : V.obj) :=
  ∀ D E, V.atPair R D E ↔ V.sub D U ∧ V.sub E W ∧ ∃ C, V.atPair H C D

theorem testSide.make (V : ZFCModel.{0}) (U W H : V.obj) :
    ∃ R, testSide V U W H R := by
  obtain ⟨R,b⟩ := V.relate (V.power U) (V.power W) (V.env H)
    (fun s => ∃ C, V.atPair (s 2) C (s 0)) (by int16410)
  refine ⟨R,fun D E => ⟨?_,?_⟩⟩
  · intro a
    obtain ⟨_,_,p,q,t⟩ := b.1 _ a
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) t
    exact ⟨(V.laws.power_spec _ _).mp p,(V.laws.power_spec _ _).mp q,(b.2 _ _ p q).mp a⟩
  rintro ⟨p,q,a⟩
  exact (b.2 _ _ ((V.laws.power_spec _ _).mpr p) ((V.laws.power_spec _ _).mpr q)).mpr a

theorem testSide.closed (c : testContext V n X Y U W H) (u : codes V n T P)
    (r : testSide V W P H R) : IU13B1.Large.Closed V n Y T W P R := by
  have h := c.algebra
  constructor
  · intro i j a b D E l
    apply (r _ _).mpr
    rcases l with ⟨x,y⟩|⟨x,y⟩
    · obtain ⟨B,s⟩ := Emb.atom_set c.left a b True
      exact ⟨fun _ m => ((x _).mp m).1,fun _ m => ((y _).mp m).1,_,h.atoms _ _ a b _ _ (.inl ⟨s,x⟩)⟩
    obtain ⟨B,s⟩ := Emb.atom_set c.left a b False
    exact ⟨fun _ m => ((x _).mp m).1,fun _ m => ((y _).mp m).1,_,h.atoms _ _ a b _ _ (.inr ⟨s,x⟩)⟩
  · intro D E m A B a b
    obtain ⟨_,_,C,l⟩ := (r _ _).mp m
    obtain ⟨L,g⟩ := Emb.difference V U C
    exact (r _ _).mpr ⟨fun _ t => ((a _).mp t).1,fun _ t => ((b _).mp t).1,_,h.neg _ _ l _ _ g a⟩
  · intro D E D' E' m v A B a b
    obtain ⟨x,y,C,l⟩ := (r _ _).mp m
    obtain ⟨_,_,F,z⟩ := (r _ _).mp v
    obtain ⟨L,g⟩ := Emb.intersection V C F
    exact (r _ _).mpr ⟨fun _ t => x _ ((a _).mp t).1,fun _ t => y _ ((b _).mp t).1,
      _,h.conj _ _ _ _ l z _ _ g a⟩
  intro i e D E m A B a b
  obtain ⟨_,_,C,l⟩ := (r _ _).mp m
  obtain ⟨L,g⟩ := IU13B1.Large.Lift.project_set c.left ((c.family _ _).mp l).1 i
  exact (r _ _).mpr ⟨fun _ t => (c.right _).mpr ((a _).mp t).choose_spec.2.1,
    fun _ t => (u _).mpr ((b _).mp t).choose_spec.2.1,_,h.some _ e _ _ l _ _ g a⟩

theorem pairedRelation.preceding (h : pairedRelation V n Y T W P D E)
    (u : codes V n X U) (w : codes V n Y W) (p : codes V n T P) :
    ∃ C, pairedRelation V n X Y U W C D := by
  obtain ⟨H,r⟩ := pairedRelation.graph u w
  obtain ⟨R,b⟩ := testSide.make V W P H
  obtain ⟨_,_,C,m⟩ := (b _ _).mp (h _ (b.closed ⟨u,w,r⟩ p))
  exact ⟨C,((r _ _).mp m).2.2⟩

end IU13B2.Dyadic.InternalTree.Loom
