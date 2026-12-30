import B2OwnStepSigned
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


/-- The decoder parameters need only a fixed initial level. Its height may
be strictly below the critical point of the issued transition. -/
theorem resumesAt.throughInitial
    (q₀ : resumesAt V D (readKit G) X ξ K f j μ Y c Z₂)
    (r : Elementary V D B j') (t₀ : V.isTrans D) (t₁ : V.isTrans B)
    (l : Inaccessible V κ) (s : levels V κ H) (u₀ : V.sub (V.app H κ) D)
    (fix : ∀ x, V.mem x (V.app H κ) → V.app j' x = x)
    (a : entrySymbol G c) (b : nextSymbol G Z₂)
    (x : V.mem X D) (w : V.mem ξ D) (y : V.mem K D) (fr : V.mem f D)
    (jb : V.mem j D) (md : V.mem μ D) (yd : V.mem Y D)
    (req : letterRequest V B (readKit G) c m ν p k n u v N χ z)
    (hit : V.atPair (V.app j' Y) Z₂ z) (lt : V.mem χ (V.app j' μ)) :
    reachedWord V B (V.app j' X) (V.app j' ξ) (V.app j' K) (V.app j' f) (V.app j' j) m k u v := by
  have lo := readKit.low G (rowLimit.card l.1 s l.2.1)
  have t := s.trans l.1.1 (at_top _ _) _ (column_codes G l s)
  have c₀ := t _ a.1
  have b₀ := t _ b.1
  have moved := q₀.shift r t₀ t₁ (fun i => u₀ _ (lo i)) (fun i => fix _ (lo i))
    x w y fr jb md yd (u₀ _ c₀) (u₀ _ b₀)
  rw [fix _ c₀,fix _ b₀] at moved
  have o : V.mem V.omega B := by
    have a₁ := (r.1.2 _ (u₀ _ (rank_omega_mem l s))).1
    rwa [fix _ (rank_omega_mem l s)] at a₁
  exact moved.decode req hit lt t₁ o (r.1.2 _ yd).1 (r.1.2 _ md).1

theorem widthStep.arrow {R₀ : V.obj → Prop} (h : widthStep V X T B j w R₀) :
    Elementary V X B j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,e,_⟩ := h
  exact e.arrow


end IU13B2.Dyadic.InternalTree.Loom
