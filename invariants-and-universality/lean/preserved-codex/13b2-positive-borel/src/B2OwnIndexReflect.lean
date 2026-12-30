import B2OwnIndexOutside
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


theorem goodMarkedSet.reflect_cofinal (h : goodMarkedSet V κ B X J)
    (k : V.Card κ) (u : V.mem V.omega κ) (s : V.sub B κ)
    (l : ∀ a, V.mem a κ → ∃ b, V.mem b B ∧ ¬V.mem b a)
    (d : V.mem j J) (r : V.mem i j) :
    ∃ y, V.mem y B ∧ V.mem y j ∧ ¬V.mem y i := by
  classical
  have o := ord_mem k.1 (h.ordinals _ d)
  obtain ⟨A,Y,cap,⟨F,f,q⟩,sub,t⟩ := h.cuts _ d
  have y := (sharp_marked_stage_ordinals o f _ q _ (ord_mem o r)).mpr r
  obtain ⟨m,vm⟩ := markedFrame.exists_table V Y A
  obtain ⟨w,vw⟩ := markedFrame.exists_table V X B
  obtain ⟨P,e,k',p⟩ := cutProgram.make V
  obtain ⟨b,a,_⟩ := constant_assignment y
  have agree := t m w vm vw _ (p.code vm 0) (p.code vw 0) b a
  have v : V.mem b w.E :=
    (vw.2 _).mpr ⟨a.1,fun _ z => ⟨sub _ (a.2 _ z).1,(a.2 _ z).2⟩⟩
  have n := (p.outside vm ((vm.2 _).mpr a)).mp
    (agree.mpr ((p.outside vw v).mpr (h.cofinal_mark k u s l)))
  by_contra no
  apply n
  refine ⟨i,y,?_⟩
  intro z _ c
  by_contra bad
  have a := (cap z).mp c
  exact no ⟨z,a.1,a.2,bad⟩

end IU13B2.Dyadic.InternalTree.Loom
