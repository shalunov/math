import B2FixedTreeGenFix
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

theorem localMove.supportedChild
    (r : localMove V δ W H κ ℓ θ R Y j (V.app W η))
    {H' : V.obj} (s : localMove V δ W H' κ' ℓ' θ' R' Y' σ r.T)
    (a : Inaccessible V η) (ed : V.mem η δ) (k : V.mem κ' r.T) :
    ∃ D B q T f, fixedClass s D B q ∧ V.sub s.I B ∧ V.sub ℓ' B ∧
      V.Map f B T ∧ V.Onto f B T ∧ V.InjOn f B ∧ V.isTrans T ∧
      (∀ x y, V.mem x B → V.mem y B → (V.mem (V.app f x) (V.app f y) ↔ V.mem x y)) ∧
      V.sub ℓ' T ∧ ∀ x, V.mem x ℓ' → V.app f x = x := by
  have v := r.issuer.v
  have o := r.issuer.h.1.1
  obtain ⟨S',w⟩ := v.restrict o ed
  have eq := v.agree w o (below_top ed) (at_top _ _)
  have b : chartBase V (V.app W η) := eq.symm ▸ chartBase.rank a w
  have z : fixedWords V (V.app W η) V.omega := eq.symm ▸ fixedWords.rank a w
  have c : fixedSelect V (V.app W η) := eq.symm ▸ fixedSelect.rank a w
  have g : fixedGenerators V (V.app W η) V.empty := eq.symm ▸ fixedGenerators.rank a w
  have l := b.lists r.before r.after r.step
  have ka := (z.move r.step r.before r.after b.omega).stock s l k
  obtain ⟨D,B,q,u⟩ := fixedSource.quotient s
  obtain ⟨i,d⟩ := u.support ka (g.move r.step r.before r.after b.omega) l k
  obtain ⟨T,f,m,p,n,t,h⟩ := collapse_extensional_factor_image
    (fun _ _ x y => u.separate ka l (c.move r.step r.before r.after b.omega) x y)
  have fix := fixedCollapseInitial m p t h (ord_mem o s.issuer.ellδ).1 d
  exact ⟨D,B,q,T,f,u,i,d,m,p,n,t,h,fun x y => fix x y ▸ (m.2 _ (d _ y)).1,fix⟩

end IU13B2.Dyadic.InternalTree.Loom
