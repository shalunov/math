import IU8101GoodPrefix

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace Category
variable {X Dm C R E W O U L x y z t : M.obj} {h n m : N M}
open ProductSpace

theorem regroup (p : Codes M X Dm C R) (v : n ≤ m)
    (hx : M.mem x (Part M X (initial M n.v))) (hy : M.mem y (Part M X (window n m)))
    (hz : M.mem z (Part M X (tail m))) :
    (full M X Dm C).merge (initial M n.v) x ((space M X Dm C (tail n)).merge (window n m) y z) =
    (full M X Dm C).merge (initial M m.v) ((head M X Dm C m).merge (initial M n.v) x y) z := by
  have a := full_split p (split_tail n)
  have b := full_split p (split_tail m)
  have w := split_window p v
  have l := split_remainder p v
  let F := full M X Dm C
  let k := initial M n.v
  let j := initial M m.v
  let t := F.merge k x ((space M X Dm C (tail n)).merge (window n m) y z)
  have ht : M.mem t F.Y := a.pair hx (l.pair hy hz)
  have h : rest M (tail n) t = _ := (a.recover hx (l.pair hy hz)).2
  have u : rest M (tail m) t = z := by
    rw [← rest_rest (show M.sub (tail m) (tail n) from l.other),h,(l.recover hy hz).2]
  have r : rest M j t = (head M X Dm C m).merge k x y := by
    have f := w.assemble (z:=rest M j t) (rest_mem (prefix_sub m) ht)
    have r₁ : rest M k (rest M j t) = x :=
      (rest_rest (prefix_mono v) t).trans (a.recover hx (l.pair hy hz)).1
    have r₂ : rest M (window n m) (rest M j t) = y := by
      rw [rest_rest (window_sub n m),← rest_rest
        (show M.sub (window n m) (tail n) from l.sub),h,(l.recover hy hz).1]
    change (head M X Dm C m).merge k (rest M k (rest M j t)) (rest M (window n m) (rest M j t)) =
      rest M j t at f
    rw [r₁,r₂] at f
    exact f.symm
  have e := b.assemble ht
  change F.merge j (rest M j t) (rest M (tail m) t) = t at e
  rw [r,u] at e
  exact e.symm

def Piece (M : Model.{u}) (_X W L : M.obj) (n m : N M) (z : M.obj) :=
  M.mem z W ∧ M.mem (rest M (initial M m.v) z) (read M L (cp n m).v)

theorem pieceD (X W L : M.obj) (n : N M) {m : Γ → N M} {z : Γ → M.obj}
    (u : Num A m) (v : V A z) : D A (fun t => Piece M X W L n (m t) (z t)) :=
  (v.mem (V.const _)).and ((restV (prefixV u.v) v).mem
    ((V.const _).rd ((Num.const n).cp u).v))

theorem piece_borel (p : Codes M X Dm C R) (g : GDelta M X Dm W O)
    (l : BoxTable M X Dm O L) (n m : N M) :
    (piChart M X Dm M.omega).Borel (fun z => Piece M X W L n m z.val) := by
  let F := piChart M X Dm M.omega
  have a := test_of_borel (C:=F) (P:=fun z => M.mem z W) ((V.root M).mem (V.const _)) g.borel
  have b := test_of_borel (C:=F) (P:=fun z =>
    M.mem (rest M (initial M m.v) z) (read M L (cp n m).v))
    ((restV (V.const _) (V.root M)).mem (V.const _))
    (finite_cylinder p (n:=m) (fun _ h => h) (l.borel p n m))
  exact (a.and b).borel

def Available (M : Model.{u}) (X Dm C W L : M.obj) (n m : N M) (x : M.obj) :=
  (head M X Dm C m).Positive (initial M n.v) (window n m) (Eligible M X Dm C W L n m) x

theorem good_step (ad : AD M) (p : Codes M X Dm C R) (g : GDelta M X Dm W O)
    (l : BoxTable M X Dm O L) (hx : M.mem x (Part M X (initial M n.v)))
    (u : Good M X Dm C W n x) :
    ∃ m, n < m ∧ Available M X Dm C W L n m x := by
  let B := full M X Dm C
  let D := space M X Dm C (tail n)
  let I := initial M n.v
  let P := fun m y => Piece M X W L n m (B.merge I x y)
  have a := full_split p (split_tail n)
  have v : ∃ m, n < m ∧ ¬ D.Small (P m) := by
    apply byContradiction
    intro k
    have f : IU8111DC.FamilyD (M:=M) (fun m y => n < m ∧ P m y) :=
      fun i y => ((Num.const n).lt i).and (pieceD X W L n i (B.mergeV I (V.const _) y))
    have w (m) : D.Small (fun y => n < m ∧ P m y) := by
      by_cases b : n < m
      · have h : D.Small (P m) := not_not.mp (fun e => k ⟨m,b,e⟩)
        exact h.mono (fun _ _ e => e.2)
      exact small_empty _ (fun _ _ e => b e.1)
    apply u
    apply (small_countable ad f w).mono
    intro y hy e
    have t := (g.2.2.2 _ (a.pair hx hy)).mp e n
    obtain ⟨m,b,r⟩ := (exhaust p (g.2.1 n) (a.pair hx hy) n).mp t
    exact ⟨m,b,e,by rw [l.2]; exact r⟩
  obtain ⟨m,f,t⟩ := v
  let H := head M X Dm C m
  have w := split_window p (le_of_lt f)
  have r := split_remainder p (le_of_lt f)
  have b := full_split p (split_tail m)
  have d : Definable (M:=M) (Piece M X W L n m) := fun z => pieceD X W L n (Num.const _) z
  have k := a.section_bp ad d (piece_borel p g l n m) hx
  refine ⟨m,f,fun bad => t ?_⟩
  apply (r.ku_bp (P:=P m) ad (fun y => d (B.mergeV I (V.const _) y)) k).mpr
  apply Small.mono bad
  intro y hy e
  let j := H.merge I x y
  have hj := w.pair hx hy
  apply (eligible_spec _ _ _ _ _ _ _ _ _).mpr
  refine ⟨hj,?_,?_⟩
  · apply byContradiction
    intro h
    apply e
    apply small_empty
    intro z hz v
    have l₁ := v.2
    rw [regroup p (le_of_lt f) hx hy hz,(b.recover hj hz).1] at l₁
    exact h l₁
  · intro h
    apply e
    apply Small.mono h
    intro z hz v
    have l₁ := v.1
    rw [regroup p (le_of_lt f) hx hy hz] at l₁
    exact l₁
end Category
end IU8101.FO
