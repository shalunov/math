import IU873PackedLift
/-! Transfer of a failed upper bound to the singleton side.
Only one internal subset of degrees is used for each candidate graph.
Failure on a positive set suffices; there is no need to claim that
positive sets of degrees are full for this step. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}

open IU873.Machine (jump jumpV jump_mono le_jump programs_of_equiv)

def Clean (B : Real M) (G : M.obj) (P : Real M → Prop) (D : M.obj) :=
  ¬∃ r y, P r ∧ Rel G r y ∧ degree y = D ∧ TLe r y ∧ ¬ TLe y (jump (join B r))

def cleanSet (B : Real M) (G : M.obj) (P : Real M → Prop) :=
  IU881.cut M (degrees M) (Clean B G P)

theorem clean_mem (B : Real M) (G : M.obj) {P : Real M → Prop} (d : Region M P)
    (L : M.obj) : M.mem L (cleanSet B G P) ↔ M.mem L (degrees M) ∧ Clean B G P L := by
  apply mem_cut
  apply D.neg
  apply D.exR; apply D.exR
  let r := (RV.view (V.last (base M))).up
  let y := RV.view (V.last (base M).up)
  exact (d r).and ((relD (V.const G) r y).and
    (((V.degree y).eq (V.root M).up.up).and
    ((D.TLe r y).and (D.TLe y (jumpV (joinV (RV.const B) r))).neg)))

theorem clean_of_no_problem (B : Real M) (G : M.obj) {P : Real M → Prop} (d : Region M P)
    (s : Real M) (e : ¬∃ p q, Problem B G P p q s) :
    M.mem (degree (join B s)) (cleanSet B G P) := by
  refine (clean_mem B G d _).mpr ⟨in_degrees _,?_⟩
  rintro ⟨r,y,t,c,h,l,b⟩
  obtain ⟨p,q,z⟩ := programs_of_equiv c l h
  exact e ⟨p,q,r,t,z,fun v => b (((degree_eq _ _).mp h).1.trans
    (join_le ((join_l _ _).trans (le_jump _)) v))⟩

variable {I a H K G : M.obj} {b C : Real M} {P : Real M → Prop}

theorem positive_inverse (d : lists M I a) (h : ImageLaw I a H b)
    (l : Listing M (essentials I a H))
    (u : CoveredRows I a H) (g : Borel G C)
    (f : Fair M fun z => ∀ y, Rel G (l.packed z) y → degree y = output I a H z)
    (v : Region M P) (p : Fair M P) (e : ¬Upper l b) :
    Positive fun s => ∃ i j, Problem b G P i j s := by
  intro w
  have n := essentials_nat d H
  have c := (l.lower_criterion n h).mpr u
  have sub : M.sub (cleanSet b G P) (degrees M) :=
    fun _ q => ((clean_mem _ _ v _).mp q).1
  have clean := (((image_iff _ _ _ _).mp h).2 _ sub).mpr
    (fair_mono w (clean_of_no_problem b G v))
  apply e
  apply fair_mono (fair_both (fair_both c f) (fair_both clean ((l.packed_fair n P).mpr p)))
  intro z r y k
  obtain ⟨y₀,j⟩ := g.2.1 (l.packed z)
  have a₀ := r.1.2 y₀ j
  have data := (l.joint_lub n a b z _).mp (TLe.refl _)
  have m : TLe (join b (l.packed z)) (l.joint a b z) :=
    join_le data.1 ((l.packed_le n _ _).mpr fun i t => (join_r _ _).trans (data.2 i t))
  have low := (join_r _ _).trans (m.trans (r.1.1 _ a₀))
  have high : TLe y₀ (jump (join b (l.packed z))) :=
    not_not.mp fun o => ((clean_mem _ _ v _).mp r.2.1).2 ⟨_,_,r.2.2,j,a₀,low,o⟩
  exact ((degree_eq _ _).mp (k.trans a₀.symm)).1.trans (high.trans (jump_mono m))

theorem upper_failure_chart (ad : AD M) (d : lists M I a) (h : ImageLaw I a H b)
    (l : Listing M (essentials I a H))
    (u : CoveredRows I a H) (f : l.Factors I a H K) (e : ¬Upper l b) :
    ∃ G : M.obj, ∃ C : Real M, Borel G C ∧
      Fair M (fun z => ∀ y, Rel G (l.packed z) y → degree y = output I a H z) ∧
      ∀ P, Region M P → Fair M P → BadChart b G P := by
  obtain ⟨G,C,g,x⟩ := l.packedOutput ad (essentials_sub _ _ _) (essentials_nat d H) f
  exact ⟨G,C,g,x,fun _ q z =>
    positive_chart ad q (positive_inverse d h l u g x q z e)⟩

end IU873
