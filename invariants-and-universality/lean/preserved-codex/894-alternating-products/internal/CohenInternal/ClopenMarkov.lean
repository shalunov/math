import CohenInternal.Transpose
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

variable {F₀ : N M → N M → Prop} {r t h l b₀ : N M}

theorem block_card (A : Real M) (k h : N M) :
    Card (slice (onBlock universeSet A k) (plus k h)) (pow h) := by
  have e : size (onBlock universeSet A k) k = 1 := by
    apply Card.value
    apply Card.one (a:=Cyl A k)
    intro w
    constructor
    · rintro ⟨x,rfl,y,_⟩
      exact (cyl_eq y).symm
    rintro rfl
    exact ⟨A,rfl,fun _ _ => rfl,trivial⟩
  have q := size_card (blockR (univR M) A k) (plus k h)
  rw [size_scale (blockR (univR M) A k) (blockL (univL k) _ (refl _)),e] at q
  exact q

theorem clopen_markov {D₀ : N M → Prop} (x : LocalPred M D₀) (f : ChoiceDef M P)
    (y : ∀ i, Local n (P i)) (c : ∀ i r, P i r → InCyl r w) (l : lo w ≤ n)
    (low : ∀ i, i < m → D₀ i → ¬Thin (P i) (plus (lo w) t))
    (high : ∀ r, stretch (tally (fun i => P i r) m) (plus t b₀) ≤ m) :
    stretch (tally D₀ m) b₀ ≤ m := by
  obtain ⟨h,rfl⟩ := apart l
  obtain ⟨z,u⟩ := tally_card x m
  obtain ⟨v,g⟩ := block_card (sample w) (lo w) h
  let s := val M z
  let a := val M v
  let H := fun i j => P (s i) (sample (a j))
  have d : SeqDef M H :=
    fun i j => f ((FnV.fixed (fnVal M z)).call i) (sampleD ((FnV.fixed (fnVal M v)).call j))
  apply matrix_markov (h:=h) (t:=t) d
  · intro i r
    let n := plus (lo w) h
    have p : Region M (P (s i)) := fun x => f (Num.const _) x
    have e : pow n ≤ stretch (size (P (s i)) n) (plus (lo w) t) := by
      apply (total _ _).resolve_right
      intro e
      exact low _ (u.has r).2 (u.has r).1 (clopen_thin p (y _) (.inr e))
    have b : size (P (s i)) n ≤ tally (H i) (pow h) := by
      apply (size_card p n).le (tally_card (SeqDef.row d i) _) (index_in (fnVal M v) (pow h))
      · rintro _ ⟨R,rfl,o⟩
        have q := g.recovers (x:=Cyl R n) ⟨R,rfl,(sample_mem w).same (c _ _ o),trivial⟩
        refine ⟨?_,q.1⟩
        unfold H a
        rw [q.2]
        exact y _ _ _ (agreeCyl (sample_mem _)) o
      rintro _ _ ⟨R,rfl,o⟩ ⟨Y,rfl,p⟩ a
      have q := g.recovers (x:=Cyl R n) ⟨R,rfl,(sample_mem w).same (c _ _ o),trivial⟩
      have b := g.recovers (x:=Cyl Y n) ⟨Y,rfl,(sample_mem w).same (c _ _ p),trivial⟩
      exact q.2.symm.trans ((congrArg _ a).trans b.2)
    unfold n at e
    rw [pow,stretch_assoc,stretch_assoc,stretch_swap 1,stretch_swap (size _ _)] at e
    exact ll (cancel_stretch e) (stretch_mono _ b)
  intro j _
  have q : tally (fun i => H i j) (tally D₀ m) ≤ tally (fun i => P i (sample (a j))) m := by
    apply (tally_card (P:=fun i => H i j) (fun i => d i (Num.const j)) _).le
      (tally_card (fun i => f i (RV.const _)) _) (fnVal M z)
    · exact fun _ v => ⟨v.1,(u.has v.2).2⟩
    exact fun _ _ o h e => u.1 _ _ o.2 h.2 e
  exact ll (stretch_mono _ q) (high _)

end CohenWords.Internal
