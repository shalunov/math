import B2FixedTreeSeparate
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

theorem fixedClass.collapse (c : fixedClass a₁ D B q)
    (ka : V.mem a₁.K A) (a : chartLists V A) (m : fixedSelect V A)
    (t : ∀ b, fixedFields V A b) :
    ∃ T f p, fixedQuotient a₁ D T f p := by
  obtain ⟨T,h,e,o,i,y,v⟩ := collapse_extensional_factor_image
    (fun _ _ u w => c.separate ka a m u w)
  obtain ⟨k,g,r⟩ := c.holds a
  obtain ⟨p,b,s⟩ := actual_seed_pull_function c.quotient e
  obtain ⟨f,l,z⟩ := actual_seed_pull_function k e
  have read x (w : V.mem x D) := seed_pull_function_read c.quotient e b s w
  have val x (w : V.mem x A) := seed_pull_function_read k e l z w
  refine ⟨T,f,p,c.points,fun _ _ u => ((c.points _).mp u).domain (t true),y,b,?_,?_,l,?_,?_,?_⟩
  · intro x w
    obtain ⟨w',u,rfl⟩ := o _ w
    obtain ⟨u',j₁,rfl⟩ := c.onto _ u
    exact ⟨_,j₁,read _ j₁⟩
  · intro x y' u w t'
    rw [read _ u,read _ w,c.atomic u w t' (t t')]
    have u' := (c.quotient.2 _ u).1
    have w' := (c.quotient.2 _ w).1
    cases t'
    · exact (v _ _ u' w').symm
    exact ⟨fun j' => congrArg (V.app h) j',i _ _ u' w'⟩
  · intro x y' u w t'
    rw [val _ u,val _ w] at t'
    exact g _ _ u w (i _ _ (k.2 _ u).1 (k.2 _ w).1 t')
  · intro x y' u w
    rw [val _ u,val _ w,v _ _ (k.2 _ u).1 (k.2 _ w).1]
    exact r _ _ u w
  intro x w
  obtain ⟨j',u,j₁,j₂⟩ := fixedSource.constant a₁ a w
  have q₁ := (c.points _).mpr u
  exact ⟨_,q₁,j₁,by rw [read _ q₁,val _ w,c.agree _ q₁,j₂]⟩

end IU13B2.Dyadic.InternalTree.Loom
