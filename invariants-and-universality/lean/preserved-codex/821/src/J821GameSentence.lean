import J821Arithmetic
import IU823Interpret
open IU16410 IU823FO
noncomputable section
namespace IU821FO.Uniform
universe u
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {p q : ∀ M : Model.{u}, E M → Prop}
variable {f g : ∀ M : Model.{u}, E M → M.obj}
variable {i j : ∀ M : Model.{u}, E M → N M}
variable {x y : ∀ M : Model.{u}, E M → Real M}

theorem B.history (h : T f) (t : T g) (b : B i) :
    B fun M s => IU823FO.history (IU823FO.val M (f M s)) (IU823FO.val M (g M s)) (i M s) :=
  B.iter (step:=fun M s n w => IU823FO.cp w (IU823FO.cp
    (IU823FO.val M (f M s) n) (IU823FO.val M (g M s) n))) B.zero b
    ((B.norm (T.at 0)).cp ((B.val h.up.up (B.norm (T.at 1))).cp (B.val t.up.up (B.norm (T.at 1)))))
theorem U.graph (a : T f) (b : T g) :
    U fun M s => Graph (val M (f M s)) (g M s) := by
  apply U.all
  apply U.iff ((T.at 0).mem b.up)
  apply U.exN
  let n := B.norm (T.at.{u} 0)
  exact (T.at 1).eq (n.v.ord (B.val a.up.up n).v)
theorem U.play {z : ∀ M : Model.{u}, E M → M.obj} (a : T f) (b : T g) (c : T z) :
    U fun M s => pairPlay (val M (f M s)) (val M (g M s)) (z M s) := by
  apply U.ex; apply U.ex
  exact (U.graph a.up.up (T.at 1)).and
    ((U.graph b.up.up (T.at 0)).and (c.up.up.eq ((T.at 1).ord (T.at 0))))
theorem U.admissible (h : T f) :
    U fun M s => ∀ z, M.mem z (f M s) → ∃ p q, pairPlay (M:=M) p q z := by
  simp only [play_iff]
  apply U.all; apply U.imp ((T.at 0).mem h.up)
  apply U.ex; apply U.ex
  exact (U.graph (T.at 1) (T.at 1)).and ((U.graph (T.at 0) (T.at 0)).and
    ((T.at 2).eq ((T.at 1).ord (T.at 0))))
theorem U.wins (a : T f) (side : Prop) : U fun M s => Wins M (f M s) side := by
  unfold Wins
  simp only [quant_strategy,quant_plays]
  apply U.ex; apply U.and (U.graph (T.at 0) (T.at 0))
  apply U.all; apply U.all
  apply U.imp (U.graph (T.at 1) (T.at 1))
  apply U.imp (U.graph (T.at 0) (T.at 0))
  let n := B.norm (T.at.{u} 0)
  let p := T.at.{u} 2
  let q := T.at.{u} 1
  let h := n.cp (B.history p q n)
  have d := (U.play p q (T.at 0)).and ((T.at 0).mem a.up.up.up.up)
  apply U.imp
  · apply U.allN
    by_cases r : side
    · simp only [r,ite_true]; exact (B.val p n).eq (B.val (T.at 3) h)
    · simp only [r,ite_false]; exact (B.val q n).eq (B.val (T.at 3) (h.cp (B.val p n)))
  · by_cases r : side
    · simp only [r,iff_true]; apply U.ex; exact d
    · simp only [r,iff_false]; apply U.neg; apply U.ex; exact d

theorem U.game (a : T f) : U fun M s => GameAD M (f M s) :=
  (U.admissible a).imp ((U.wins a True).or (U.wins a False))

/-- One and the same formula with only the payoff variable free,
uniform for every assignment in every structure of this universe. -/
theorem gameFormula :
    ∃ φ : Formula, Scoped 1 φ ∧ ∀ (M : Model.{u}) (s : E M),
      φ.holds M.mem s ↔ GameAD M (s 0) := by
  obtain ⟨φ,h⟩ := U.game (T.at.{u} 0)
  exact ⟨ren (fun _ => 0) φ,ren_scoped _ _ (fun _ => Nat.zero_lt_succ _) _,
    fun M s => (ren_holds M s _ φ).trans (h _ _)⟩
end IU821FO.Uniform
