import CohenInternal.Omissions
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

theorem rare_or {Q : N M → Prop} (q : LocalPred M Q)
    (d : LocalPred M D₀) (e : LocalPred M D₁) (a : Rare m (S b₀) D₀)
    (b : Rare m (S b₀) D₁) (u : ∀ i, i < m → Q i → D₀ i ∨ D₁ i) : Rare m b₀ Q := by
  have p := union_count (tally_card q m) (tally_card d m) (tally_card e m)
    (fun i => (d i).and (i.lt (Num.const _))) (fun i => (e i).and (i.lt (Num.const _)))
    (fun i y => (u i y.2 y.1).imp (fun h => ⟨h,y.2⟩) (fun h => ⟨h,y.2⟩))
  apply cancel_stretch (n:=1)
  apply ll (stretch_mono _ (stretch_mono _ p))
  unfold Rare at a b
  rw [show (1:N M) = S 0 from rfl,stretch_s,stretch_s,stretch_zero,stretch_zero,
    ←stretch_add,add_swap,stretch_add]
  rw [stretch_s,←stretch_add] at a b
  exact sum_mono a b

theorem rare_union (d : SeqDef M F₀)
    (f : ∀ i, i < pow h → Rare m (plus b₀ h) (F₀ i)) :
    Rare m b₀ (fun s => ∃ i, i < pow h ∧ F₀ i s) := by
  let H := fun s i => i < pow h ∧ F₀ i s
  have u : SeqDef M H := fun s i => (i.lt (Num.const _)).and (d i s)
  have v : LocalPred M (fun s => ∃ i, H s i) := by
    intro Γ C I i;apply D.exN
    exact u i.up (Num.norm (V.last C))
  have a : Inside (fun s => cp (minim (H s)) s) :=
    graph_exists ((minD (P:=fun z => H (asN M z))
      (u (Num.norm (V.root M)).up (Num.norm (V.last _)))).cp (Num.norm (V.root M)))
  have e : tally (fun s => ∃ i, H s i) m ≤ area (pow h) m F₀ := by
    apply (tally_card v m).le (area_card d _ _) a
    · intro s y
      have p := (min_spec (SeqDef.row u s) y.1).1
      exact ⟨_,s,p.1,⟨p.2,y.2⟩,rfl⟩
    exact fun _ _ _ _ t => (cp_inj t).2
  have x : stretch (area (pow h) m F₀) (plus b₀ h) ≤ times (pow h) m := by
    rw [area,← stretched_sum (tally_rows d _)]
    exact sigma_mono (stretched_in (tally_rows d _) _) (inside_const _) f
  rw [power_left,stretch_assoc] at x
  exact ll (stretch_mono _ e) (cancel_stretch x)

def requests (b h : N M) := plus (S b) h

theorem paid_trials {g : Grid n (pow h)} (f : Inside a) (d : LocalPred M D₀)
    (v : ∀ i, i < pow (requests b₀ h) → a i < n)
    (inj : ∀ i j, i < pow (requests b₀ h) → j < pow (requests b₀ h) → a i = a j → i = j)
    (z : ∀ i, i < pow (requests b₀ h) →
      Rare (volume (pow h) n) (plus (S b₀) (requests b₀ h))
        (fun s => g.get s (a i) = 0 ∧ D₀ s)) :
    Rare (volume (pow h) n) b₀ D₀ := by
  let F := fun i s => g.get s (a i) = 0 ∧ D₀ s
  let m := pow (requests b₀ h)
  have y : SeqDef M F :=
    fun i s => ((g.getD s ((FnV.fixed f).call i)).eq (Num.const _)).and (d s)
  have e : LocalPred M (fun s => ∃ i, i < m ∧ F i s) := by
    intro Γ C I i
    apply D.exN
    let j := Num.norm (V.last C)
    exact (j.lt (Num.const _)).and (y j i.up)
  apply rare_or d (omitsD g f m) e (omit_rare f v inj) (rare_union y z)
  intro s _ t
  by_cases b : Omits g a m s
  · exact .inl b
  obtain ⟨i,x⟩ := not_forall.mp b
  obtain ⟨l,k⟩ := Classical.not_imp.mp x
  exact .inr ⟨i,l,not_not.mp k,t⟩

end CohenWords.Internal
