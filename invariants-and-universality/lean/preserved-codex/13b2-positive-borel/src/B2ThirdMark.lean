import B2ShiftWord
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

/-- The first two coordinates are the original diagram and address
    predicate. The third is reserved before the critical point is chosen. -/
theorem jointMark.third (a : Inaccessible V δ) (v : levels V δ W)
    (b : V.sub H (V.app W δ)) (m : V.Map ρ δ (V.app W δ)) (p : V.sub P (V.app W δ)) :
    ∃ Z i, jointMark V δ W H ρ Z ∧ V.mem i V.omega ∧ (∀ x, V.atPair Z i x ↔ V.mem x P) := by
  obtain ⟨S,s⟩ := jointMark.make a v b m
  let i := V.succ (V.succ V.empty)
  have w : V.mem i V.omega := V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  have u : V.empty ≠ i := by
    intro e
    have h : V.mem V.empty i := below_top (at_top _ _)
    exact not_self ((congrArg (fun x => V.mem x i) e).mp h)
  have t : V.succ V.empty ≠ i := by
    intro e
    have h : V.mem (V.succ V.empty) i := at_top _ _
    exact not_self ((congrArg (fun x => V.mem x i) e).mp h)
  obtain ⟨Z,z⟩ := V.cut (V.app W δ) (push S (push i (V.env P)))
    (fun s => (V.mem (s 0) (s 1) ∧ ¬ ∃ x, s 0 = V.ordered (s 2) x) ∨
      ∃ x, V.mem x (s 3) ∧ s 0 = V.ordered (s 2) x) (by sets16410)
  have keep (k x) (n : k ≠ i) : V.atPair Z k x ↔ V.atPair S k x := by
    constructor
    · intro h
      rcases ((z _).mp h).2 with w|⟨_,_,e⟩
      · exact w.1
      exact (n (ordered_inj (M := V) e).1).elim
    intro h
    refine (z _).mpr ⟨s.small _ h,.inl ⟨h,?_⟩⟩
    rintro ⟨_,e⟩
    exact n (ordered_inj (M := V) e).1
  refine ⟨Z,i,⟨fun _ h => ((z _).mp h).1,fun x => (keep _ x u).trans (s.left _),
    fun x => (keep _ x t).trans (s.right _)⟩,w,?_⟩
  intro x
  constructor
  · intro h
    rcases ((z _).mp h).2 with w|⟨_,l,e⟩
    · exact (w.2 ⟨_,rfl⟩).elim
    exact (ordered_inj (M := V) e).2.symm ▸ l
  intro h
  exact (z _).mpr ⟨rank_limit_closed_ordered v a.1.1 (inaccessible_no_last_rank a)
    (v.ordinals a.1.1 (at_top _ _) _ (a.1.1.1 _ a.2.1 _ w)) (p _ h),.inr ⟨_,h,rfl⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
