import B2OwnBoundDecode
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


theorem boardCoding.store (V : ZFCModel.{0}) (D : V.obj) :
    ∃ U, ∀ X, V.AtMost X D → V.isTrans X → (∃ x, V.mem x X) → V.mem X U := by
  obtain ⟨P,c⟩ := V.cartesian D D
  obtain ⟨B,b⟩ := V.cut (V.power P) (V.env D) (fun s =>
    ∃ X f, boardCoding V (s 1) (s 0) X f) (ZFCModel.D.some (ZFCModel.D.some (boardCoding.code V 3 2 1 0)))
  change ∀ R, V.mem R B ↔ V.mem R (V.power P) ∧ ∃ X f, boardCoding V D R X f at b
  have h : V.D (fun s => ∃ f, boardCoding V (s 2) (s 1) (s 0) f) :=
    ZFCModel.D.some (boardCoding.code V 3 2 1 0)
  obtain ⟨φ,o⟩ := h
  have val R X : φ.holds V.mem (push X (push R (V.env D))) ↔ ∃ f, boardCoding V D R X f :=
    o _
  obtain ⟨U,k⟩ := V.laws.replacement φ (V.env D) B (by
    intro R r
    obtain ⟨_,X,f,a⟩ := (b _).mp r
    refine ⟨X,(val R X).mpr ⟨f,a⟩,fun Y s => ?_⟩
    obtain ⟨F,w⟩ := (val _ _).mp s
    exact w.unique a)
  refine ⟨U,fun X m t u => ?_⟩
  obtain ⟨f,a,w⟩ := V.onto_of_small m u
  obtain ⟨R,r⟩ := V.relate D D (V.env f) (fun s =>
    ∃ x y, V.atPair (s 2) (s 0) x ∧ V.atPair (s 2) (s 1) y ∧ V.mem x y) (by sets16410)
  change V.Rel D D R (fun i j => ∃ x y, V.atPair f i x ∧ V.atPair f j y ∧ V.mem x y) at r
  have g : boardCoding V D R X f := by
    refine ⟨t,a,?_,?_⟩
    · intro x s
      obtain ⟨i,d,rfl⟩ := w _ s
      exact ⟨_,d,(a.2 _ d).2⟩
    intro i d j v x y l z
    rw [r.2 _ _ d v]
    refine ⟨?_,fun p => ⟨_,_,l,z,p⟩⟩
    rintro ⟨x',y',u',v',e⟩
    rwa [←map_at a l,←map_at a z,map_at a u',map_at a v']
  refine (k _).mpr ⟨R,(b _).mpr ⟨(V.laws.power_spec _ _).mpr ?_,_,_,g⟩,(val _ _).mpr ⟨_,g⟩⟩
  intro z s
  obtain ⟨i,j,d,v,rfl⟩ := r.1 _ s
  exact (product_entry c _ _).mpr ⟨d,v⟩

end IU13B2.Dyadic.InternalTree.Loom
