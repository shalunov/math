import CohenInternal.RowLottery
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

variable {D₀ D₁ : N M → Prop} {x y : Γ → Real M} {K₀ : Γ → N M}

open Representation (indexed)
variable {L₀ : Series M} {u c₀ a₁ : N M}

variable {g : Grid n w} {s₀ z l₀ : N M}

variable {v : N M}

def Tag (e k : N M) (B : Real M) (H : M.obj) (i y : N M) :=
  ∃ V Y, Output (lo e) (join B (atTime M H i)) V ∧ Output (hi e) (join B (atTime M H i)) Y ∧
    y = cp (Cyl V k) (Cyl Y k)

def tag (e k : N M) (B : Real M) (H : M.obj) (i : N M) := minim (Tag e k B H i)

theorem tagD (e k : N M) (B : Real M) (H : M.obj) : SeqDef M (Tag e k B H) := by
  intro Γ C I J i j
  apply D.exR;apply D.exR
  let x := (RV.view (V.last C)).up
  let y := RV.view (V.last C.up)
  let b := ((RV.const B).join (Listing.Path.timeD (V.const H) i)).up.up
  exact (outputD (Num.const _) b x).and ((outputD (Num.const _) b y).and
    (j.up.up.eq ((cylD x (Num.const _)).cp (cylD y (Num.const _)))))

theorem tag_in (e k : N M) (B : Real M) (H : M.obj) : Inside (tag e k B H) :=
  graph_exists (minD (P:=fun z => Tag e k B H (asN M z))
    (tagD _ _ _ _ (Num.norm (V.root M)).up (Num.norm (V.last _))))

theorem tag_eq {V Y : Real M} {H : M.obj}
    (z : Output (lo e) (join B (atTime M H i)) V)
    (y : Output (hi e) (join B (atTime M H i)) Y) (k : N M) :
    tag e k B H i = cp (Cyl V k) (Cyl Y k) := by
  obtain ⟨V',Y',s,b,u⟩ :=
    (min_spec (SeqDef.row (tagD e k B H) i) ⟨_,V,Y,z,y,rfl⟩).1
  have f : Fiber (indexed (lo e)) B V' (atTime M H i) := s
  have g : Fiber (indexed (hi e)) B Y' (atTime M H i) := b
  rw [f.unique z,g.unique y] at u
  exact u

theorem all_distinct (f : Fn M) (n : N M) (h : ∀ i j, i < j → j < n → f i ≠ f j) :
    ∀ i j, i < n → j < n → f i = f j → i = j := by
  intro i j a b e
  rcases total i j with (q|q)|q
  · exact q
  · exact (h _ _ q b e).elim
  exact (h _ _ q a e.symm).elim

end CohenWords.Internal
