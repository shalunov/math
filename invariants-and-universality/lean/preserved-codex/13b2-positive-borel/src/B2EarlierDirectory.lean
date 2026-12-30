import B2EarlierLiteral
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


/-- Bound one genuine large short move for each possible earlier
    critical point, all with the same prescribed support. -/
def earlierDirectory (V : ZFCModel.{0}) (δ W C ℓ θ A D : V.obj) :=
  ∀ k, V.mem k C → ∃ R Y j, ∃ a : localMove V δ W V.empty k ℓ θ R Y j A,
    V.mem a.issue.record D

theorem earlierWidths.directory (u : earlierWidths V δ κ F)
    (l : Inaccessible V δ) (v : levels V δ W) (o : V.Ordinal θ) (t : V.mem δ θ)
    (a : V.mem A (V.app W δ)) (b : V.isTrans A) (w : V.mem ℓ A)
    (kd : V.mem κ ℓ) (ld : V.mem ℓ δ) :
    ∃ D, V.mem D (V.app W δ) ∧ earlierDirectory V δ W F ℓ θ A D := by
  have kr := (ord_mem l.1.1 ld).1 _ kd
  have small := v.ordinals l.1.1 (at_top _ _) _ (l.1.1.1 _ ld _ kd)
  have fx := rank_subset_mem v small (fun x r => ((u x).mp r).1)
  obtain ⟨B,z⟩ := V.relate F (V.app W δ) (push V.omega (push δ (push V.empty
    (push θ (push A (V.env ℓ)))))) (fun s =>
      moveCode V (s 2) (s 3) (s 4) (s 0) (s 5) (s 6) (s 1) ∧ ∃ y, s 1 = V.ordered (s 7) y)
    (by apply ZFCModel.D.both; apply moveCode.definable; sets16410)
  change V.Rel F (V.app W δ) B (fun k x =>
    moveCode V V.omega δ V.empty k θ A x ∧ ∃ y, x = V.ordered ℓ y) at z
  have valid k (m : V.mem k F) x (r : V.mem x (V.app W δ)) :=
    moveCode.exact l v (H:=V.empty) (fun y p => (V.laws.empty_spec y p).elim)
      ((u _).mp m).2.1 ((u _).mp m).2.2.1 o t a b ⟨_,w⟩ r
  obtain ⟨g,m,e⟩ := select z (by
    intro k h
    obtain ⟨r,s⟩ := (u k).mp h
    obtain ⟨R,Y,j,⟨q⟩⟩ := s.earlierIssue l v a b (b _ w _ (kr _ r)) (kr _ r) ld o t
    exact ⟨_,q.table,(valid _ h _ q.table).mpr ⟨_,_,_,_,q,rfl⟩,_,rfl⟩)
  obtain ⟨D,y,h⟩ := rank_image_closed l v fx m
  refine ⟨D,y,?_⟩
  intro k t₀
  obtain ⟨r,d,w₀⟩ := e _ t₀
  obtain ⟨i,R,Y,j,q,w₁⟩ := (valid _ t₀ _ (m.2 _ t₀).1).mp r
  have eq : i = ℓ := (ordered_inj (M:=V) (w₁.symm.trans w₀)).1
  subst i
  exact ⟨R,Y,j,q,(h _).mpr ⟨_,t₀,w₁ ▸ (m.2 _ t₀).2⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
