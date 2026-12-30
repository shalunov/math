import B2OtherOccurrence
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

theorem alphabet_occurs {M : ZFCModel.{0}} {D F : M.obj}
    (a : moveAlphabet M D F) : M.Onto F M.omega D := by
  intro y v
  obtain ⟨E,r⟩ := M.relate D D (M.env y) (fun s => s 0 = s 1) (by sets16410)
  obtain ⟨I,J,m,q,h⟩ := a.2 D E (fun z t => ⟨z,t,(r.2 _ _ t t).mpr rfl⟩)
  have u := h y v
  exact ⟨_,(m.2 _ v).1,u.2.1.symm.trans ((r.2 _ _ v (q.2 _ v).1).mp u.2.2).symm⟩

theorem lengthRead.visible (r : lengthRead V δ (V.app a₀.H δ) d)
    (u : a₀.ext.mem oo a₀.ext.omega) (w : V.mem μ δ)
    (h : Inaccessible V δ) :
    ∃ b, a₀.ext.mem b a₀.ext.omega ∧ ∀ e κ, a₀.ext.mem e a₀.ext.omega →
      a₀.ext.mem b e →
      (∀ i, a₀.ext.mem i e → a₀.ext.mem (a₀.ext.app (a₀.emb.j d) (a₀.ext.app a₀.F i)) (a₀.emb.j κ)) →
      a₀.ext.mem oo e ∧ V.mem μ κ := by
  have y := a₀.levelsOk.ordinals h.1.1 (at_top _ _) _ w
  have q := rank_limit_closed_ordered a₀.levelsOk h.1.1 (inaccessible_no_last_rank h) y y
  obtain ⟨i,v,x⟩ := alphabet_occurs a₀.table _ ((a₀.emb.mem _ _).mpr q)
  obtain ⟨b,bw,t⟩ : ∃ b, a₀.ext.mem b a₀.ext.omega ∧
      ∀ e, a₀.ext.mem e a₀.ext.omega → a₀.ext.mem b e → a₀.ext.mem oo e ∧ a₀.ext.mem i e := by
    rcases a₀.ext.omega_ord.2.2 _ _ v u with eq|lt|lt
    · exact ⟨oo,u,fun _ _ g => ⟨g,eq.symm ▸ g⟩⟩
    · exact ⟨oo,u,fun _ ew g => ⟨g,(ord_mem a₀.ext.omega_ord ew).1 _ g _ lt⟩⟩
    exact ⟨i,v,fun _ ew g => ⟨(ord_mem a₀.ext.omega_ord ew).1 _ g _ lt,g⟩⟩
  refine ⟨b,bw,?_⟩
  intro e κ ew eb g
  have y₁ := g _ (t _ ew eb).2
  rw [x,lift_app a₀.emb r.1 q,r.2 _ _ w q,a₀.emb.mem] at y₁
  exact ⟨(t _ ew eb).1,y₁⟩

end IU13B2.Dyadic.InternalTree.Loom
