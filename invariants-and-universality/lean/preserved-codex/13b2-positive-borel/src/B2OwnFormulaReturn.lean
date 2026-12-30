import B2OwnFormulaArrow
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



def deskCut (V : ZFCModel.{0}) (o A k ℓ i I K E F W q B f L g : V.obj) :=
  V.isTrans A ∧ V.isTrans B ∧ internalElementary V o A B f ∧ V.atPair i A B ∧
  (∀ x, V.mem x A → ∃ y, V.atPair f x y ∧ V.atPair i x y) ∧
  (∀ x, V.mem x k → V.atPair f x x) ∧ (∃ y, V.atPair f k y ∧ V.sub ℓ y) ∧
  deskSpan V A B f I ∧ deskQuotient V A B f I K E F L g ∧ V.sub L W ∧
  ∀ x, V.mem x L → ∃ y, V.atPair g x y ∧ V.atPair q x y

theorem deskCut.form (V : ZFCModel.{0}) (o a k l i p u e h w q b f r g : Nat) :
    V.D (fun s => deskCut V (s o) (s a) (s k) (s l) (s i) (s p) (s u) (s e) (s h) (s w) (s q) (s b) (s f) (s r) (s g)) := by
  unfold deskCut Sets.isTrans
  repeat' first | apply move_elementary | apply deskSpan.form | apply deskQuotient.form | apply ZFCModel.D.atom | apply ZFCModel.D.sub | apply ZFCModel.D.atPair | apply ZFCModel.D.both | apply ZFCModel.D.imp | apply ZFCModel.D.some | apply ZFCModel.D.every

theorem deskCut.read (a : widthArrow V X T i κ ℓ I K E F W q)
    (m : V.mem A X) (k : V.mem κ A) :
    deskCut V V.omega A κ ℓ i I K E F W q B f L j ↔
      returnCut V A κ ℓ i I K E F W q B f L j := by
  unfold deskCut
  rw [elementary_code,deskQuotient.read]
  constructor
  · rintro ⟨s,t,c,e,v,h,⟨_,b,u⟩,p,r,l,g⟩
    refine ⟨s,t,c,(map_at a.arrow.1 e).symm,?_,fun x w => map_at c.1 (h x w),
      by rwa [map_at c.1 b],(deskSpan.read c.1).mp p,r,l,?_⟩
    · intro x w
      obtain ⟨_,d,z⟩ := v _ w
      exact (map_at c.1 d).trans (map_at a.arrow.1 z).symm
    intro x w
    obtain ⟨_,d,z⟩ := g _ w
    exact (map_at r.map d).trans (map_at a.classes.map z).symm
  intro u
  refine ⟨u.source,u.target,u.arrow,by rw [u.image]; exact (a.arrow.1.2 _ m).2,
    ?_,?_,⟨_,(u.arrow.1.2 _ k).2,u.jump⟩,(deskSpan.read u.arrow.1).mpr u.span,
    u.classes,u.included,?_⟩
  · intro x w
    refine ⟨_,(u.arrow.1.2 _ w).2,?_⟩
    rw [u.restriction _ w]
    exact (a.arrow.1.2 _ (a.trans _ m _ w)).2
  · intro x w
    have e := (u.arrow.1.2 _ (u.source _ k _ w)).2
    rwa [u.fixes _ w] at e
  intro x w
  refine ⟨_,(u.classes.map.2 _ w).2,?_⟩
  rw [u.agrees _ w]
  exact (a.classes.map.2 _ (u.included _ w)).2

end IU13B2.Dyadic.InternalTree.Loom
