import CohenInternal.FairTickets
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

/-- At internal depth k, lottery numbers below tickets k index a finite
uniform space. The table map may have repeated values. -/
structure Series (M : Model.{u}) where
  tickets : Fn M
  table : Fn M
  ticketsIn : Inside tickets
  tableIn : Inside table
  nonempty : ∀ k, 0 < tickets k

variable {L₀ : Series M}

def Series.args (L₀ : Series M) (j u k i : N M) :=
  cp (cp j (L₀.table (cp k i))) u

theorem Series.args_in (L₀ : Series M) (j u k : N M) : Inside (L₀.args j u k) :=
  graph_exists (((Num.const _).cp ((FnV.fixed L₀.tableIn).call
    ((Num.const k).cp (Num.norm (V.root M))))).cp (Num.const _))

def Loses (L₀ : Series M) (j w k c : N M) (B : Real M) (i : N M) :=
  ¬OpenCode c (L₀.args j w k i) B

theorem losesD (L₀ : Series M) (j w : N M) (k : Num C I) (a : Num C J)
    (b : RV C x) (i : Num C K₀) :
    D C (fun z => Loses L₀ j w (I z) (J z) (x z) (K₀ z)) :=
  (openCodeD a (((Num.const _).cp ((FnV.fixed L₀.tableIn).call (k.cp i))).cp (Num.const _)) b).neg

def Later (L₀ : Series M) (j w c b : N M) (B : Real M) :=
  ∃ h, ∀ k, h ≤ k → Rare (L₀.tickets k) b (Loses L₀ j w k c B)

theorem laterD (L₀ : Series M) (j w : N M) (c : Num C I) (b : Num C J)
    (x₀ : RV C x) : D C (fun z => Later L₀ j w (I z) (J z) (x z)) := by
  apply D.exN;apply D.allN
  let k := Num.norm (V.last C.up)
  apply D.imp ((Num.norm (V.last C)).up.le k)
  apply rareD (Q:=fun z => Loses L₀ j w (asN M z.2) (I z.1.1) (x z.1.1))
    ((FnV.fixed L₀.ticketsIn).call k) b.up.up
  exact losesD _ _ _ k.up c.up.up.up x₀.up.up.up (Num.norm (V.last _))

theorem Rare.relax (h : Rare m (plus t b₀) D₀) : Rare m b₀ D₀ := by
  have l (n : N M) : n ≤ stretch n t := by
    apply D.ind (r:=fun i => n ≤ stretch n i) _ _ _ t
    · exact (Num.const _).le (stretchD (Num.const _) (Num.norm (V.root M)))
    · rw [stretch_zero];exact refl _
    intro i g
    rw [stretch_s];exact ll g (leP _ _)
  unfold Rare at h
  rw [comm t b₀,stretch_assoc] at h
  exact ll (l _) h

theorem Rare.some (h : Rare m 1 D₀) (p : 0 < m) (v : LocalPred M D₀) :
    ∃ i, i < m ∧ ¬D₀ i := by
  apply byContradiction;intro z
  have q : m ≤ tally D₀ m :=
    (segment_card m).subset (tally_card v m) fun i l => ⟨not_not.mp (fun a => z ⟨i,l,a⟩),l⟩
  have y := ll (stretch_mono 1 q) h
  rw [show (1:N M) = S 0 from rfl,stretch_s,stretch_zero] at y
  have x := strictR m p
  rw [p0] at x
  exact nlt y x

end CohenWords.Internal
