import B2IssuerBookActual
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


theorem elementary_self_arrow (V : ZFCModel.{0}) (X : V.obj) :
    ∃ f, IU13B1.Large.Elementary V X X f ∧ ∀ x, V.mem x X → V.atPair f x x := by
  obtain ⟨R,r⟩ := V.relate X X (V.env X) (fun s => s 1 = s 0) (by sets16410)
  change V.Rel X X R (fun x y => y = x) at r
  obtain ⟨f,g,e⟩ := select r (fun _ w => ⟨_,w,rfl⟩)
  refine ⟨f,⟨g,fun x y u v q => (e _ u).symm.trans (q.trans (e _ v)),?_⟩,
    fun x w => by simpa only [e _ w] using (g.2 _ w).2⟩
  intro n _ U Y l m D E test s t a b j
  have eq := V.laws.ext U Y (fun i => (l i).trans (m i).symm)
  subst Y
  have y := (l _).mp a
  have z := (l _).mp b
  have p := graph_ext z y (fun i w => (j _ w).trans (e _ (y.2 _ w).1))
  subst t
  obtain ⟨H,h⟩ := V.relate (V.power U) (V.power U) (V.env U) (fun s => s 0 = s 1) (by sets16410)
  change V.Rel (V.power U) (V.power U) H Eq at h
  have extract {a b} (r : V.atPair H a b) : a = b := by
    obtain ⟨_,_,i,j,k⟩ := h.1 _ r
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) k
    exact (h.2 _ _ i j).mp r
  have add {a b} (a₁ : V.sub a U) (q : a = b) : V.atPair H a b := by
    subst b
    have t := (V.laws.power_spec _ _).mpr a₁
    exact (h.2 _ _ t t).mpr rfl
  have c : Closed V n X X U U H := by
    constructor
    · intro i j _ _ A B t
      rcases t with ⟨p,q⟩|⟨p,q⟩ <;>
        exact add (fun _ v => ((p _).mp v).1) (V.laws.ext A B (fun _ => (p _).trans (q _).symm))
    · intro A B r Y Z p q
      obtain rfl := extract r
      exact add (fun _ v => ((p _).mp v).1) (V.laws.ext Y Z (fun _ => (p _).trans (q _).symm))
    · intro A B C D r t Y Z p q
      obtain rfl := extract r
      obtain rfl := extract t
      have u : V.sub A U := by
        obtain ⟨_,_,i,_,k⟩ := h.1 _ r
        obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) k
        exact (V.laws.power_spec _ _).mp i
      exact add (fun _ v => u _ ((p _).mp v).1) (V.laws.ext Y Z (fun _ => (p _).trans (q _).symm))
    intro i _ A B r Y Z p q
    obtain rfl := extract r
    apply add _ (V.laws.ext Y Z (fun _ => (p _).trans (q _).symm))
    intro w t
    obtain ⟨_,_,d⟩ := (p _).mp t
    exact (l _).mpr d.1
  rw [extract (test _ c)]

end IU13B2.Dyadic.InternalTree.Loom
