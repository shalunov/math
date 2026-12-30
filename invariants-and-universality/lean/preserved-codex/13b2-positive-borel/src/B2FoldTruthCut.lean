import B2RosterCopyActual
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


theorem innerCut.unique {C : innerCriterion V} (r : innerCut V C a b c d P)
    (s : innerCut V C a b c d Q) : P = Q := by
  apply V.laws.ext
  intro t
  exact ⟨fun y => (s.2 _ (r.1 _ y)).mpr ((r.2 _ (r.1 _ y)).mp y),
    fun y => (r.2 _ (s.1 _ y)).mpr ((s.2 _ (s.1 _ y)).mp y)⟩

theorem innerCut.total {C : innerCriterion V} (r : innerCut V C a b c d P) (x : V.obj) :
    V.mem x P ↔ V.mem x a ∧ C x a b c d :=
  ⟨fun h => ⟨r.1 _ h,(r.2 _ (r.1 _ h)).mp h⟩,fun h => (r.2 _ h.1).mpr h.2⟩

theorem innerCut.asAtom {b : Bool} (r : innerCut V (innerAtom V b) U i j U P)
    (g : codes V n A U) (l : V.mem i n) (m : V.mem j n) :
    atom V U P i j (b = true) := by
  intro h
  rw [r.total]
  refine and_congr_right fun v => ?_
  have u := (g _).mp v
  have eq : ((b = true ∧ V.app h i = V.app h j) ∨ (¬b = true ∧ V.mem (V.app h i) (V.app h j))) ↔
      testAt V b (V.app h i) (V.app h j) := by cases b <;> simp [testAt]
  rw [eq]
  refine ⟨?_,fun p => ⟨_,(u.2 _ l).2,_,(u.2 _ m).2,p⟩⟩
  rintro ⟨x,a,y,c,q⟩
  rwa [map_at u a,map_at u c]

theorem innerCut.asProj (r : innerCut V (innerProj V) U D n i P)
    (g : codes V n A U) (s : V.sub D U) : IU13B1.Large.project V n A D i P := by
  intro h
  rw [r.total]
  constructor
  · rintro ⟨w,t,v,z⟩
    exact ⟨t,v,(chartColumn.iff ((g _).mp w) ((g _).mp (s _ v))).mp z⟩
  rintro ⟨t,v,z⟩
  exact ⟨(g _).mpr z.1,t,v,(chartColumn.iff z.1 z.2.1).mpr z⟩

end IU13B2.Dyadic.InternalTree.Loom
