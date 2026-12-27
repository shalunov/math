import D8111BorelRanks

/-! Exact countable-section projection on the play chart. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

variable {r : Real M} {X : M.obj}
theorem isolatedD (u : RV A x) (d : V A a) (q : Num A i) (w : Num A j) :
    D A (fun t => Isolated (x t) (a t) (i t) (j t)) := by
  apply D.and (splitsD u d q w).neg
  apply D.allN; apply D.exN
  exact longD u.up.up d.up.up q.up.up w.up.up
    (Num.norm (V.last A)).up (Num.norm (V.last A.up))

theorem isolated_visible (σ : (plays M).Sigma X) (h : Thin r) (q w : N M) :
    Visible X (fun z => Isolated r z q w) := by
  have u := stage_visible σ h q
  apply ((visible_splits σ (r:=r) q w u).neg σ).and σ
  apply visible_all σ (R:=fun i z => ∃ v, Long r z q w i v)
  · intro Γ A i a n d
    apply D.exN
    exact longD (RV.const _) d.up (Num.const _) (Num.const _) n.up (Num.norm (V.last _))
  intro i
  apply visible_ex σ (R:=fun v z => Long r z q w i v)
  · exact fun n d => longD (RV.const r) d (Num.const q) (Num.const w) (Num.const i) n
  exact fun v => (visible_const σ (Pre w v)).and σ ((visible_const σ (i < lo v)).and σ (u v))

theorem domain_visible (σ : (plays M).Sigma X) (h : Thin r) :
    Visible X (Domain r) := by
  apply visible_ex σ (R:=fun q z => ∃ w, Isolated r z q w)
  · intro Γ A i a n d
    apply D.exN
    exact isolatedD (RV.const r) d.up n.up (Num.norm (V.last _))
  intro q
  exact visible_ex σ (R:=fun w z => Isolated r z q w)
    (fun n d => isolatedD (RV.const r) d (Num.const q) n) (isolated_visible σ h q)

theorem thin_projection (h : Thin r) : (plays M).Borel (Projection r) := by
  intro S σ
  have v := domain_visible σ h
  exact ⟨_,v.has,fun p => (event_at v.1 p).trans (projection_iff h p).symm⟩

theorem countable_projection (dc : DC M) {P : Triple M → Prop}
    (h : (triple M).Borel P)
    (t : ∀ p : Plays M, AtMostCountable M (fun y => P (p,y))) :
    (plays M).Borel (fun p => ∃ y, P (p,y)) := by
  obtain ⟨r,d,e⟩ := extract (tripleBasis M) dc h
  have thin : Thin r := by
    intro p
    obtain ⟨J,m⟩ := t p
    refine ⟨J,fun f g u v a b z => ?_⟩
    have l := (branch_iff u).mp a
    have n := (branch_iff v).mp b
    exact closed_injective d u v l n (m (realOf f) (realOf g)
      ((e (p,_)).mpr (closed_sound d u l).1) ((e (p,_)).mpr (closed_sound d v n).1) z)
  have eq : (fun p : Plays M => ∃ y, P (p,y)) = Projection r := by
    funext p
    apply propext
    constructor
    · rintro ⟨y,m⟩
      have u := encode_in r p y
      exact ⟨_,u,(branch_iff u).mpr (closed_complete d ((e (p,y)).mp m))⟩
    rintro ⟨f,u,b⟩
    exact ⟨realOf f,(e (p,_)).mpr (closed_sound d u ((branch_iff u).mp b)).1⟩
  exact (congrArg (plays M).Borel eq).mpr (thin_projection thin)

theorem escape_borel (dc : DC M) (F : M.obj) (h : BorelIncidence M F) (t : Sections M F) :
    (plays M).Borel (Escape M F) :=
  countable_projection (P:=Witnesses M F) dc (witnesses_borel F h) (witnesses_countable F t)

theorem payoff_borel (dc : DC M) (F : M.obj) (h : BorelIncidence M F) (t : Sections M F)
    {k n : N M} {W : M.obj} (w : Board M F k n W) :
    (plays M).Borel (WinSet M W) :=
  board_borel w (escape_borel dc F h t)

theorem payoff_codes (dc : DC M) (F : M.obj) (h : BorelIncidence M F) (t : Sections M F)
    (k n : N M) : ∃ W, Board M F k n W ∧ HasEvaluation (playBasis M) (WinSet M W) := by
  obtain ⟨W,w⟩ := board_exists M F k n
  exact ⟨W,w,(plays_codes dc _).mp (payoff_borel dc F h t w)⟩

end IU8111DC
