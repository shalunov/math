import MartinLR.Grid.Entry
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule
open RR.Internal.Cubical

/-- The current root and an earlier sibling are disjoint for every
    crossing tape, including tapes with an ambiguous limiting scalar. -/
theorem separate (X : Real M) {p : N M} (v : Before d (S a) p b)
    (x : rank X d = a) (y : rank X p = b) : False := by
  have g := rank_grow X (n:=d) (a:=S a) (by rw [x];exact next _) p
  have z := rankLower X p d
  rw [y,comm p d] at z
  exact nlt (ll v z) g

/-- A leaf entry graph. The position is chronological within the
    parent history, before completion or termination is considered. -/
structure Entries (M : Model.{u}) where
  has : N M → N M → N M → N M → N M → Prop
  graph : ∀ {Γ : Type u} {A : Ctx M Γ} {I P J D B : Γ → N M},
    Num A I → Num A P → Num A J → Num A D → Num A B →
      IU823FO.D A (fun z => has (I z) (P z) (J z) (D z) (B z))
  ordered : ∀ i p j k d a l b, j < k →
    has i p j d a → has i p k l b → Before d (S a) l b

namespace Entries
variable (E : Entries M)
def Path (m k p : N M) (x : Real M) :=
  p = tab k (look p) ∧
    ∀ i, i < k → ∃ d, d ≤ m ∧ E.has i (tab i (look p)) (look p i) d (rank x d)

theorem pathD (m k : N M) : ChoiceDef M (E.Path m k) := by
  intro Γ A I X p x
  let i := Num.norm (V.last A)
  let d := Num.norm (V.last A.up)
  have t : FnV A (fun z => look (I z)) := p.up.look i
  refine (p.eq ((Num.const k).tab t)).and
    (D.allN ((i.lt (Num.const _)).imp (D.exN ((d.le (Num.const _)).and ?_))))
  exact E.graph i.up (i.up.tab t.up.up) (p.up.up.look i.up) d (rankD x.up.up d)

theorem pathLocal (m k p : N M) : Local m (E.Path m k p) := by
  rintro x y v ⟨r,h⟩
  refine ⟨r,fun i hi => ?_⟩
  obtain ⟨d,l,g⟩ := h _ hi
  exact ⟨d,l,by rwa [←rank_agree (v.mono l)]⟩

theorem unique {x : Real M} {p q : N M} (a : E.Path m k p x)
    (b : E.Path m k q x) : p = q := by
  have v : ∀ i, i < k → look p i = look q i := by
    intro i hi
    apply Classical.byContradiction
    intro w
    have h : ∃ j, j < k ∧ look p j ≠ look q j := ⟨i,hi,w⟩
    let z := Num.norm (V.root M)
    obtain ⟨j,⟨l,r⟩,g⟩ := Machine.least (P:=fun j => j < k ∧ look p j ≠ look q j)
      ((z.lt (Num.const _)).and (((Num.const _).look z).eq ((Num.const _).look z)).neg) h
    have e : tab j (look p) = tab j (look q) :=
      tab_mono_eq (Lottery.look_in p) (Lottery.look_in q) (fun y hy =>
        Classical.byContradiction fun t => g _ hy ⟨tll hy (le_of_lt l),t⟩)
    obtain ⟨d,_,v⟩ := a.2 j l
    obtain ⟨s,_,z⟩ := b.2 j l
    rw [e] at v
    rcases total (look p j) (look q j) with (u|u)|u
    · exact r u
    · exact separate x (E.ordered _ _ _ _ _ _ _ _ u v z) rfl rfl
    exact separate x (E.ordered _ _ _ _ _ _ _ _ u z v) rfl rfl
  exact a.1.trans ((tab_mono_eq (Lottery.look_in p) (Lottery.look_in q) v).trans b.1.symm)

theorem packed (m k b : N M) : sigma b (fun p => size (E.Path m k p) m) ≤ pow m :=
  pack (E.pathD _ _) (fun i _ => E.pathLocal _ _ i)
    (fun _ _ h _ _ x y => ne_of_lt h (E.unique x y))

end Entries

/-- Integer-cleared telescoping sum of weights 1/(k(k+1)), with
    zero-based rows. The length and the common denominator are internal. -/
theorem telescope (u : Inside f)
    (v : ∀ i, i < n → S i*S (S i)*f i ≤ q) :
    S n * sigma n f ≤ n*q := by
  apply D.ind (r:=fun n' => n' ≤ n → S n' * sigma n' f ≤ n'*q) _ _ _ n (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp ((timesD i.s (sigmaD i (FnV.fixed u))).le (timesD i (Num.const _)))
  · intro _
    rw [sigma0 u,←mul_eq _ 0,times_zero]
    exact zle _
  intro i ih h
  have p := Sle.mp h
  have g := add_bound (mul_lle (S (S i)) (ih (le_of_lt p))) (v i p)
  apply dropL (show 0 < S i from ltS.mpr (zle _))
  rw [sigmaS u,plus_eq,
    show S i*(S (S i)*(sigma i f+f i)) =
      S (S i)*(S i*sigma i f)+S i*S (S i)*f i by grind]
  exact ll g (Or.inl (by simp only [succ_add];grind))

theorem valid_budget (u : Inside f)
    (v : ∀ i, i < n → S i*S (S i)*f i ≤ q) : sigma n f ≤ q :=
  dropL (show 0 < S n from ltS.mpr (zle _))
    (ll (telescope u v) (mul_rle (le_of_lt (next _)) _))

theorem history_budget (E : Entries M) (m : N M) (u : Inside f)
    (v : ∀ i, i < n → ∃ b, S i*S (S i)*f i ≤
       sigma b (fun p => size (E.Path m (S i) p) m)) :
    sigma n f ≤ pow m :=
  valid_budget u (fun i hi => by
    obtain ⟨b,w⟩ := v i hi
    exact ll w (E.packed m (S i) b))
end Schedule

end MartinLR.Grid
