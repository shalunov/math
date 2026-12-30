import B2OwnClubReflect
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


def prefixWord (V : ZFCModel.{0}) (κ o x n z f : V.obj) :=
  (∃ m, m = V.succ n ∧ V.Map f m κ) ∧ V.atPair f o x ∧
    ∀ i y, V.atPair z i y → ∀ j, j = V.succ i → V.atPair f j y

theorem prefixWord.map (h : prefixWord V κ V.empty x n z f) : V.Map f (V.succ n) κ := by
  obtain ⟨_,rfl,s⟩ := h.1
  exact s

theorem prefixWord.make (r : V.mem x κ) (w : V.mem n V.omega) (m : V.Map z n κ) :
    ∃ f, prefixWord V κ V.empty x n z f := by
  obtain ⟨R,p⟩ := V.relate (V.succ n) κ (push V.empty (push x (V.env z))) (fun s =>
    (s 0 = s 2 ∧ s 1 = s 3) ∨ ∃ i, s 0 = V.succ i ∧ V.atPair (s 4) i (s 1)) (by sets16410)
  change V.Rel (V.succ n) κ R (fun j a =>
    (j = V.empty ∧ a = x) ∨ ∃ i, j = V.succ i ∧ V.atPair z i a) at p
  have lo (i) (l : V.mem (V.succ i) (V.succ n)) : V.mem i n := by
    rcases (V.mem_succ _ _).mp l with e|e
    · exact (ord_mem V.omega_ord w).1 _ e _ (at_top _ _)
    rw [← e]
    exact at_top _ _
  obtain ⟨f,b,d⟩ := select p (by
    intro j a
    rcases omega_split (V.omega_ord.1 _ (V.laws.infinity.1.2 _ w) _ a) with rfl|⟨i,_,rfl⟩
    · exact ⟨_,r,.inl ⟨rfl,rfl⟩⟩
    exact ⟨_,(m.2 _ (lo _ a)).1,.inr ⟨_,rfl,(m.2 _ (lo _ a)).2⟩⟩)
  refine ⟨_,⟨_,rfl,b⟩,?_,?_⟩
  · have a : V.mem V.empty (V.succ n) := by
      rcases V.omega_ord.2.2 _ _ V.laws.infinity.1.1 w with e|e|e
      · exact (V.mem_succ _ _).mpr (.inr e)
      · exact below_top e
      exact (V.laws.empty_spec _ e).elim
    have c := ((d _ a).resolve_right (fun ⟨i,e,_⟩ => V.succ_ne i e.symm)).2
    exact c ▸ (b.2 _ a).2
  rintro i y e _ rfl
  have u := (pair_domain m e).1
  have q := natIncrement w u
  obtain ⟨j,t,l⟩ := (d _ q).resolve_left (fun e => V.succ_ne _ e.1)
  obtain rfl := V.succ_inj (V.omega_ord.1 _ w _ u) (V.omega_ord.1 _ w _ (pair_domain m l).1) t
  rw [← map_at m e,map_at m l]
  exact (b.2 _ q).2

end IU13B2.Dyadic.InternalTree.Loom
