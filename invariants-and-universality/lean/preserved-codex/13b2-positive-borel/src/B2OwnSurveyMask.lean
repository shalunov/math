import B2OwnSurveyTabulate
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


/-- A mask entry equal to the length indicates a fixed argument.
A smaller entry selects that coordinate, also for repeated arguments. -/
def maskFits (V : ZFCModel.{0}) (Y m n Q z t a b : V.obj) :=
  ∀ j, V.mem j m →
    (V.app Q j = n ∧ V.app a j = V.app b j ∧ V.mem (V.app a j) Y) ∨
    (V.mem (V.app Q j) n ∧ V.app a j = V.app z (V.app Q j) ∧ V.app b j = V.app t (V.app Q j))

theorem maskFits.make (w : V.mem m V.omega) (am : V.Map a V.omega U)
    (bm : V.Map b V.omega W) (zs : V.Map z n J) (ts : V.Map t₀ n L)
    (h : ∀ i, V.mem i m → (V.app a i = V.app b i ∧ V.mem (V.app a i) Y) ∨
      ∃ k, V.mem k n ∧ V.app a i = V.app z k ∧ V.app b i = V.app t₀ k) :
    ∃ Q, V.Map Q m (V.succ n) ∧ maskFits V Y m n Q z t₀ a b := by
  obtain ⟨_,r⟩ := V.relate m (V.succ n) (push a (push b (push z (push t₀ (push Y (V.env n))))))
    (fun s => ∃ x y, V.atPair (s 2) (s 0) x ∧ V.atPair (s 3) (s 0) y ∧
      ((s 1 = s 7 ∧ x = y ∧ V.mem x (s 6)) ∨
       (V.mem (s 1) (s 7) ∧ V.atPair (s 4) (s 1) x ∧ V.atPair (s 5) (s 1) y)))
    (by sets16410)
  change V.Rel m (V.succ n) _ (fun i k => ∃ x y, V.atPair a i x ∧ V.atPair b i y ∧
      ((k = n ∧ x = y ∧ V.mem x Y) ∨ (V.mem k n ∧ V.atPair z k x ∧ V.atPair t₀ k y))) at r
  obtain ⟨Q,d,g⟩ := select r (by
    intro i l
    have u := V.omega_ord.1 _ w _ l
    have x := (am.2 _ u).2
    have y := (bm.2 _ u).2
    rcases h i l with p|⟨k,v,e,f⟩
    · exact ⟨n,at_top _ _,_,_,x,y,.inl ⟨rfl,p⟩⟩
    exact ⟨k,below_top v,_,_,x,y,.inr ⟨v,e.symm ▸ (zs.2 _ v).2,f.symm ▸ (ts.2 _ v).2⟩⟩)
  refine ⟨Q,d,?_⟩
  intro i l
  obtain ⟨x,y,p,q,u⟩ := g i l
  rw [map_at am p,map_at bm q]
  exact u.imp_right fun t => ⟨t.1,(map_at zs t.2.1).symm,(map_at ts t.2.2).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
