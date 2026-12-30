import B2SubtreeSelected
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


/-- The earlier response ordinal itself can be used as a critical
    point. Forgetting the mark here makes no assertion about the
    subtype that the resulting embedding must ultimately realize. -/
theorem highRow.plainWidth (r : highRow G a₀ d X f τ W A j i L β μ N)
    (a : Inaccessible V δ) : lawfulWidth V V.omega δ V.empty μ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,law,_⟩ := r.same
  obtain ⟨m,o,c,s⟩ := lawfulWidth.iff.mp law
  refine lawfulWidth.iff.mpr ⟨m,o,c,?_⟩
  intro l u v θ b z
  obtain ⟨H,Y,k,h,t,e,_,w,fix,jump,hits,_⟩ := s _ u v _ b z
  have q := (ord_mem a.1.1 m).1 _ o _ V.laws.infinity.1.1
  have x := h.trans b (at_top _ _) _ w _ q
  exact ⟨H,Y,k,h,t,e,x,w,fix,jump,hits,by rw [fix _ q]; exact fun _ _ => Iff.rfl⟩

def earlierWidths (V : ZFCModel.{0}) (δ κ C : V.obj) :=
  ∀ x, V.mem x C ↔ V.mem x κ ∧ lawfulWidth V V.omega δ V.empty x

theorem earlierWidths.make (V : ZFCModel.{0}) (δ κ : V.obj) :
    ∃ C, earlierWidths V δ κ C := by
  obtain ⟨C,t⟩ := V.cut κ (push V.omega (push δ (V.env V.empty)))
    (fun s => lawfulWidth V (s 1) (s 2) (s 3) (s 0)) (lawfulWidth.code V 1 2 3 0)
  exact ⟨C,t⟩

def earlierFilter (V : ZFCModel.{0}) (δ P U : V.obj) :=
  ∀ r, V.mem r U ↔ V.mem r P ∧ ∃ μ Y, r = V.ordered μ Y ∧ lawfulWidth V V.omega δ V.empty μ

theorem earlierFilter.make (V : ZFCModel.{0}) (δ P : V.obj) :
    ∃ U, earlierFilter V δ P U := by
  obtain ⟨U,t⟩ := V.cut P (push V.omega (push δ (V.env V.empty)))
    (fun s => ∃ μ Y, s 0 = V.ordered μ Y ∧ lawfulWidth V (s 1) (s 2) (s 3) μ)
    (by
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.both
      · sets16410
      apply lawfulWidth.code)
  exact ⟨U,t⟩

end IU13B2.Dyadic.InternalTree.Loom
