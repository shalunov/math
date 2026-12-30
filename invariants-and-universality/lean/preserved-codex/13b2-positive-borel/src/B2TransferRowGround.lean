import B2TransferRowChoice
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


theorem ampleCarrier.variation (h : ampleCarrier V δ W X) (c : chartLists V X) (D : V.obj) :
    variationScheme V X δ D := by
  intro η _ e A _ a P px p f _ n _ i _ l
  have r := h.base
  have o := h.large.1.1
  have eq := a.agrees c.trans (fun _ b => h.contains _ (r.mono o (at_top _ _) e _ b)) r o e
  rw [eq] at p
  obtain ⟨R,b⟩ := V.relate P X (push X (push D (push n (push i (V.env f)))))
    (fun s => chosenVariation V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1))
      (by unfold chosenVariation nativeAlter nativeMap extendsOne Sets.sub; sets16410)
  change V.Rel P X R (chosenVariation V X D n i f) at b
  obtain ⟨g,m,y⟩ := select b (fun _ t => l _ (c.trans _ px _ t) t)
  have z := (h.stocks _ (r.mono o (at_top _ _) e _ p)).rows (fun _ t => t) m
  exact ⟨_,z,c.mapRange z m,fun _ _ t => ⟨_,(m.2 _ t).1,(m.2 _ t).2,y _ t⟩⟩

theorem chosenVariation.actual (c : chartLists V X) (b : codes V n X U)
    (d : V.sub E U) (m : V.Map f P U) (q : IU13B1.Large.project V n X E i L)
    (k : V.mem x P) (nw : V.mem n V.omega) (l : V.mem y X) :
    chosenVariation V X E n i f x y ↔ IU13B1.Large.column V n X (V.app f x) y i ∧
      (V.mem (V.app f x) L ↔ V.mem y E) := by
  have v := (m.2 _ k).1
  have fx := c.tuple nw ((b _).mp v)
  constructor
  · rintro ⟨s,t,h,g,u⟩
    have e := map_at m h
    subst s
    have col := (nativeAlter.iff c fx l).mp g
    refine ⟨col,?_,fun e => (q _).mpr ⟨_,e,col⟩⟩
    intro a
    obtain ⟨z,ze,w⟩ := (q _).mp a
    have zx := c.tuple nw w.2.1
    exact (extendsOne.actual b d ((b _).mpr col.2.1)).mp
      (u z zx ((nativeAlter.iff c fx zx).mpr w) ((extendsOne.actual b d (d _ ze)).mpr ze))
  rintro ⟨col,e⟩
  refine ⟨_,fx,(m.2 _ k).2,(nativeAlter.iff c fx l).mpr col,?_⟩
  intro z zx r u
  have t := (nativeAlter.iff c fx zx).mp r
  have v := (extendsOne.actual b d ((b _).mpr t.2.1)).mp u
  exact (extendsOne.actual b d ((b _).mpr col.2.1)).mpr (e.mp ((q _).mpr ⟨_,v,t⟩))

end IU13B2.Dyadic.InternalTree.Loom
