import B2ChartContinue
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


/-- A finite assignment of variables to the slots of the elementary
    diagram. Quantifiers use a new slot, even for formulas with more
    than the default number of free positions. -/
theorem fixedTreeAdm (V : ZFCModel.{0}) (φ : Formula)
    (b : Nat) (r : Nat → Nat) (h : ∀ i, r i < b) :
    Adm V (fun X s => sharpClassSat V.mem (fun x => V.mem x X) (s ∘ r) φ) := by
  induction φ generalizing b r with
  | eq i j => exact Emb.equal V _ _
  | mem i j => exact Emb.member V _ _
  | bot =>
    exact (Emb.equal V 0 0).neg.congr (by intro X s; simp [sharpClassSat])
  | imp φ ψ ih jh => exact (ih b r h).imp (jh b r h)
  | all φ ih =>
    have p := ih (b+1) (push b r) (by
      rintro (_|i)
      · exact Nat.lt_succ_self _
      exact Nat.lt_succ_of_lt (h i))
    refine (p.all b).congr ?_
    intro X s
    rw [sharpClassSat]
    apply forall_congr'
    intro x
    have eq : Function.update s b x ∘ push b r = push x (s ∘ r) := by
      funext i
      cases i with
      | zero => exact Function.update_self _ _ _
      | succ i => exact Function.update_of_ne (Nat.ne_of_lt (h i)) _ _
    rw [eq]

theorem relativeTicket.move {C : Pred V}
    (p : relativeTicket V C) (e : Elementary V X Y j)
    (a : V.isTrans X) (b : V.isTrans Y) (n : Nat)
    (d : V.mem c X) (w : ∀ i, i < n → V.mem (s i) X) :
    C X (paramValue V n s c) ↔
    C Y (paramValue V n (fun i => V.app j (s i)) (V.app j c)) := by
  obtain ⟨φ,u⟩ := p
  let r (i : Nat) := if i < n then i else n
  have adm := fixedTreeAdm V φ (n+1) r (by intro i; unfold r; split <;> omega)
  have g (t : Nat → V.obj) (x : V.obj) : paramValue V n t x ∘ r = paramValue V n t x := by
    funext i
    by_cases l : i < n <;> simp [paramValue,r,l]
  have l := elementary_transfer_parameters e adm n s d w
  rw [g,g] at l
  rw [← u X a _ (by intro i; unfold paramValue; split; exact w _ ‹_›; exact d),
    ← u Y b _ (by intro i; unfold paramValue; split
                  · exact (e.1.2 _ (w _ ‹_›)).1
                  exact (e.1.2 _ d).1)]
  exact l


end IU13B2.Dyadic.InternalTree.Loom
