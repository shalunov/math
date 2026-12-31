import CohenInternal.Decision
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Reading Listing.Lottery Listing.Lottery.Shift

open IU823FO.Machine (Smallest)

/-- The event of obtaining every prefix of the fixed target, using
the least confirming certificates of the original partial index. -/
def Correct (p : Op M) (B Z R : Real M) :=
  ∀ k, ∃ d, Writes p B R d (Cyl Z k)

theorem Correct.bit (h : Correct p B Z R) (i : N M) :
    Decides p B R i (IU823FO.bit Z i) := by
  obtain ⟨_,u⟩ := h (S i)
  obtain ⟨z,_,v,b⟩ := u i (by rw [Cyl,lo_tab];exact next _)
  rw [Cyl,look_tab (bitIn Z) (next _),bit_bool] at b
  exact ⟨z,v,b⟩

theorem Correct.true_of_output (u : run p (graph (join B R)) = graph Z) : Correct p B Z R :=
  writes_true u

theorem atom_below (h : Relative99 (Correct p B Z) w) : TLe Z B := by
  obtain ⟨q,e⟩ := decision_test p
  obtain ⟨r,t⟩ := realize (projectL q ident (kon w))
  apply Listing.graph_iff.mp
  refine ⟨r,Real.by_mem fun i => ?_⟩
  rw [← bit_one,← bit_one,t,graph_spec,acceptedL_iff]
  constructor
  · intro y
    obtain ⟨x,g,k⟩ := y.meets h.many
    obtain ⟨_,a,b⟩ := (e _ _ _).mp g
    obtain ⟨_,u,v⟩ := k.bit (lo i)
    exact v.symm.trans ((congrArg lo (u.eq a)).trans b)
  intro y
  apply h.majority
  intro x g
  apply (e _ _ _).mpr
  rw [← y]
  exact g.bit _

variable {x y : Γ → Real M} {H₁ H₂ : Γ → N M}

theorem writesD (p : Op M) (b : RV C x) (r : RV C y) (d : Num C H₁) (k : Num C H₂) :
    D C (fun z => Writes p (x z) (y z) (H₁ z) (H₂ z)) := by
  have h := (writesPC p ident.left.left ident.left.right ident.right.left ident.right.right).localPred
    (((cylD b d).cp (cylD r d)).cp (d.cp k))
  simp only [lo_cp,hi_cp] at h
  apply h.congr
  intro z
  have f := agreeCyl (sample_mem (Cyl (x z) (H₁ z)))
  have g := agreeCyl (sample_mem (Cyl (y z) (H₁ z)))
  exact ⟨fun a => a.transfer (refl _) (fun _ l => (f _ l).symm) (fun _ l => (g _ l).symm),
    fun a => a.transfer (refl _) f g⟩

theorem correctD {z : Γ → Real M} (p : Op M) (b : RV C x) (h : RV C z) (r : RV C y) :
    D C (fun t => Correct p (x t) (z t) (y t)) := by
  apply D.allN;apply D.exN
  exact writesD p b.up.up r.up.up (Num.norm (V.last C.up))
    (cylD h.up.up (Num.norm (V.last C)).up)

theorem atom_thin (p : Op M) (den : Density M) (a : ¬TLe Z B) (k : N M) :
    Thin (Correct p B Z) k := by
  apply byContradiction; intro t
  obtain ⟨w,h⟩ := den (fun r => correctD p (RV.const B) (RV.const Z) r) ⟨k,t⟩
  exact a (atom_below h)

end CohenWords.Internal
