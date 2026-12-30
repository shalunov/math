import B2NonlinearTest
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
variable {CL LL₀ π₁ QQ : a₀.ext.obj} {Z₁ Z₂ C₁ I₁ H₁ : V.obj}

theorem tagPolicy.widths
    (z : tagPolicy G a₀ d c X ξ τ W A₀ j K L xx RR PP II JJ)
    (t : responseLedger a₀ d Q RR PP II JJ)
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (l : Woodin V δ)
    (w : a₀.ext.mem nn a₀.ext.omega) :
    ∃ μ κ, V.mem κ δ ∧ V.mem μ κ ∧
      a₀.ext.app (a₀.emb.j d) (a₀.ext.app JJ nn) = a₀.emb.j μ ∧
      a₀.ext.app (a₀.emb.j d) (a₀.ext.app a₀.F (a₀.ext.app II nn)) = a₀.emb.j κ := by
  obtain ⟨r,μ,Y,e,er,u⟩ := z.replyWidth t h d₀ w
  obtain ⟨κ,y,k,v⟩ := z.width t w
  have a := (a₀.table.1.2 _ (t.run.indices.2 _ w).1).1
  rw [v,a₀.emb.mem] at a
  have g := (t.replies.2 _ w).1
  rw [← e,er,a₀.emb.mem] at g
  rw [v,lift_app a₀.emb d₀.1 a,d₀.2 _ _ k a,a₀.emb.mem] at u
  refine ⟨μ,κ,k,u,?_,?_⟩
  · rw [← e,er,lift_app a₀.emb d₀.1 g,d₀.2 _ _ (l.1.1.1.1 _ k _ u) g]
  rw [v,lift_app a₀.emb d₀.1 a,d₀.2 _ _ k a]

/-- The label graph is built from the actual reply tape, not from
    an external enumeration of stages. -/
theorem tagPolicy.labelGraph
    (z : tagPolicy G a₀ d c X ξ τ W A₀ j K L xx RR PP II JJ)
    (t : responseLedger a₀ d Q RR PP II JJ)
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (l : Woodin V δ)
    (a : a₀.ext.Map CL (a₀.emb.j D) a₀.ext.omega) :
    ∃ P, a₀.ext.Map P (a₀.emb.j D) (a₀.emb.j δ) ∧
      ∀ i, V.mem i D → ∃ μ κ, V.mem κ δ ∧ V.mem μ κ ∧
        a₀.ext.app P (a₀.emb.j i) = a₀.emb.j μ ∧
        a₀.ext.app (a₀.emb.j d) (a₀.ext.app JJ (a₀.ext.app CL (a₀.emb.j i))) = a₀.emb.j μ ∧
        a₀.ext.app (a₀.emb.j d) (a₀.ext.app a₀.F
          (a₀.ext.app II (a₀.ext.app CL (a₀.emb.j i)))) = a₀.emb.j κ := by
  obtain ⟨Y,m,s⟩ := joinMaps a t.replies
  obtain ⟨P,b,g⟩ := joinMaps m (lift_map a₀.emb d₀.1)
  refine ⟨P,b,?_⟩
  intro i u
  have v := (a₀.emb.mem _ _).mpr u
  obtain ⟨μ,κ,k,r,q,e⟩ := z.widths t h d₀ l (a.2 _ v).1
  exact ⟨μ,κ,k,r,by rw [g _ v,s _ v,q],q,e⟩


end IU13B2.Dyadic.InternalTree.Loom
