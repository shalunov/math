import B2TraceTypeChoose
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


/-- A mark on the first issuer. Its entries are legal earlier answers
    whose own issuers can carry every saved positive test. -/
def testBank (V : ZFCModel.{0}) (δ P R c Z U : V.obj) :=
  ∀ r, V.mem r U ↔ V.mem r P ∧ ∃ μ Y, r = V.ordered μ Y ∧
    lawfulWidth V V.omega δ Z μ ∧
    ∀ χ z, V.mem χ μ → V.atPair R χ z → V.atPair Y c z

theorem testBank.make (V : ZFCModel.{0}) (δ P R c Z : V.obj) :
    ∃ U, testBank V δ P R c Z U := by
  obtain ⟨U,h⟩ := V.cut P (push V.omega (push δ (push Z (push R (V.env c)))))
    (fun s => ∃ μ Y, s 0 = V.ordered μ Y ∧ lawfulWidth V (s 1) (s 2) (s 3) μ ∧
      ∀ χ z, V.mem χ μ → V.atPair (s 4) χ z → V.atPair Y (s 5) z)
    (by
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.both
      · sets16410
      apply ZFCModel.D.both
      · apply lawfulWidth.code
      sets16410)
  exact ⟨_,h⟩

theorem testBank.read (h : testBank V δ P R c Z U) (e : V.atPair U μ Y) :
    V.atPair P μ Y ∧ lawfulWidth V V.omega δ Z μ ∧
    ∀ χ z, V.mem χ μ → V.atPair R χ z → V.atPair Y c z := by
  obtain ⟨x,_,_,eq,g⟩ := (h _).mp e
  obtain ⟨rfl,rfl⟩ := ordered_inj eq
  exact ⟨x,g⟩

theorem testBank.refines (h : testBank V δ P R c Z U) (l : Inaccessible V δ) :
    earlierFilter V δ U U := by
  intro r
  refine ⟨fun x => ⟨x,?_⟩,fun x => x.1⟩
  obtain ⟨_,μ,Y,e,law,_⟩ := (h _).mp x
  refine ⟨μ,Y,e,?_⟩
  obtain ⟨m,o,g,s⟩ := lawfulWidth.iff.mp law
  refine lawfulWidth.iff.mpr ⟨m,o,g,?_⟩
  intro j u v θ b z
  obtain ⟨H,Y,k,h,t,e,_,w,fix,jump,hits,_⟩ := s _ u v _ b z
  have q := (ord_mem l.1.1 m).1 _ o _ V.laws.infinity.1.1
  have x := h.trans b (at_top _ _) _ w _ q
  exact ⟨H,Y,k,h,t,e,x,w,fix,jump,hits,by rw [fix _ q]; exact fun _ _ => Iff.rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
