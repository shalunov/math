import B2ExtendTestPad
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


theorem pairedRelation.evaluate (h : pairedRelation V n X Y U W D E)
    (u : codes V n X U) (w : codes V n Y W) (x : V.isTrans X) (y : V.isTrans Y)
    (ox : V.sub V.omega X) (oy : V.sub V.omega Y) (nw : V.mem n V.omega) (e : Nat) :
    paddedTest V n X Y (fun s => extendsOne V D (s e)) (fun s => extendsOne V E (s e)) := by
  obtain ⟨k,f⟩ := (relativeTicket.succ V 0 1).slots x y
  obtain ⟨l,g⟩ := (relativeTicket.atPair V 0 1 2).slots x y
  refine ⟨max k l + 2,?_⟩
  intro m P Q H c sub r p b
  obtain ⟨i,mi,ni,b₁⟩ := b.take
  obtain ⟨j,mj,nj,b₂⟩ := b₁.take
  have ne : i ≠ j := (nj 0).symm
  have si : slotSucc V P Q H i j := by
    apply f _ _ _ _ c (push i (V.env j))
    · rintro (_|z); exact mi.1; exact mj.1
    apply (b₂.narrow (le_max_left _ _)).fresh
    rintro (_|z)
    · exact .inr ⟨1,rfl⟩
    exact .inr ⟨0,rfl⟩
  have sj : slotSucc V P Q H j i := by
    apply f _ _ _ _ c (push j (V.env i))
    · rintro (_|z); exact mj.1; exact mi.1
    apply (b₂.narrow (le_max_left _ _)).fresh
    rintro (_|z)
    · exact .inr ⟨0,rfl⟩
    exact .inr ⟨1,rfl⟩
  have d := c.numbers mi.1 mj.1 ne ox oy (c.zero mi.1 mj.1 ne x y)
    (c.zero mj.1 mi.1 ne.symm x y) si sj
  refine c.extendsOne sub u w h (p e).1 (p e).2 nw ?_
  intro v a
  have t := V.omega_ord.1 _ nw _ a
  refine c.lookup (p e).1 mi.1 (sub _ a) (ni e).symm
    (fun z => mi.2 (z ▸ a)) (ox _ t) (oy _ t) (d _ t).1 ?_
  apply g _ _ _ _ c (push (r e) (push i (V.env v)))
  · rintro (_|_|z)
    · exact (p e).1
    · exact mi.1
    exact sub _ a
  apply (b₂.narrow (le_max_right _ _)).fresh
  rintro (_|_|z)
  · exact .inr ⟨e+2,rfl⟩
  · exact .inr ⟨1,rfl⟩
  exact .inl a

end IU13B2.Dyadic.InternalTree.Loom
