import IU882CoinOpenMass
open IU823FO IU16410 IU882 IU821FO Classical
noncomputable section
namespace IU882.Coin
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5500000
set_option maxRecDepth 7000
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M} {r t : Γ → Real M}
variable {P T : Real M → Prop} {B x y z : Real M} {j k m n w : N M}
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
local infixl:70 " *ₘ " => times
variable {μ : M.obj}

theorem positive_weight (k : N M) : ∃ x, M.mem x (weight 1 k) := by
  let q : QPos M := ⟨1,S (pow k),next 0,llt (zle _) (next _)⟩
  refine ⟨qCode q,?_⟩
  rw [weight_spec,qRead_code,and_iff_right (qCode_mem q)]
  change (1:N M) *ₘ pow k < 1 *ₘ S (pow k)
  rw [one_mul,one_mul]; exact next _

theorem pow_growth (k : N M) : k < pow k := by
  apply D.ind (r:=fun i => i < pow i) _ _ _ k
  · let i := Num.norm (V.root M)
    exact i.lt (stretchD (Num.const _) i)
  · exact pow_pos _
  · intro i h
    have q := strictR (pow i) (pow_pos i)
    rw [p0] at q
    rw [pow,stretch_s]
    exact llt (Sle.mpr h) q

theorem vanishing {v : M.obj} (p : ∀ k, M.sub v (weight 1 k)) : v = M.empty := by
  apply M.ext; intro z
  apply iff_of_false _ (M.empty_spec _)
  intro t
  let q := qRead M z
  have h := ((weight_spec _ _ _).mp (p q.den z t)).2
  change q.num *ₘ pow q.den < 1 *ₘ q.den at h
  have e := mul_strict_of_pos_left q.num_pos (pow_growth q.den)
  have w : (1:N M) ≤ q.num := Sle.mpr q.num_pos
  have b : (1:N M) *ₘ q.den ≤ q.num *ₘ q.den :=
    w.elim (fun a => .inl (congrArg (fun i => times i q.den) a))
      (fun a => .inr (mul_strict_of_pos_right q.den_pos a))
  exact nlt b (IU823FO.trans e h)

theorem null_closed (l : NativeFair M μ) (B : Real M)
    (h : read M μ (event (fun x => ¬OpenAt B 0 x)) = M.empty) :
    Null (fun x => ¬OpenAt B 0 x) := by
  intro k
  have v : ∃ n, M.sub (read M μ (event (outside B 0 n))) (weight 1 k) := by
    apply byContradiction; intro bad
    have t := (closed_mass l B 0).2.2 _ (weight_mem 1 k) (by
      intro i
      rw [values_read,roster_read (outsideD _ _)]
      have q := l.1.1.2 _ (event_open (outsideR B 0 i) (stageL _ _ _).neg.overt)
      exact (cut_comparable q (weight_mem _ _)).resolve_left fun a => bad ⟨i,a⟩)
    rw [h] at t
    obtain ⟨z,e⟩ := positive_weight k
    exact M.empty_spec _ (t z e)
  obtain ⟨n,a⟩ := v
  obtain ⟨O,u⟩ := solo_open (outsideR B 0 n) (stageL _ _ _).neg.overt
  obtain ⟨E,e⟩ := Fair.wrap (row O 0)
  have same : OpenAt E k = outside B 0 n := by
    funext x; apply propext
    apply Iff.trans _ (u x)
    exact exists_congr fun w => and_congr ((e k w).trans (Fair.row_matches O 0 w).symm) Iff.rfl
  exact ⟨E,(capacity_iff l E k).mpr (by rwa [same]),fun x t => by
    rw [same]; exact fun r => t (stage_open _ r)⟩

def BorelNull (μ : M.obj) (P : Real M → Prop) :=
  ∃ Z, M.mem Z (ActualBorel M) ∧ read M μ Z = M.empty ∧ ∀ x, P x → M.mem x.v Z

theorem from_borel (ad : AD M) (l : NativeFair M μ) (d : Region M P) (h : BorelNull μ P) :
    Null P := by
  apply byContradiction; intro bad
  obtain ⟨W,p,u⟩ := closed_core ad d bad
  obtain ⟨Z,z,e,b⟩ := h
  have v := probability_mono l.1 (closed_borel W 0) z (by
    intro x hx
    have h := (event_spec (P:=fun x => ¬OpenAt W 0 x) (fun a => (openR _ _ a).neg) x).mp hx
    obtain ⟨a,rfl⟩ := (C_spec _).mp h.1
    rw [view_eq] at h
    exact b _ (u _ h.2))
  rw [e] at v
  exact p (null_closed l W (M.ext _ _ fun x =>
    ⟨v x,fun a => (M.empty_spec _ a).elim⟩))

theorem to_borel (ad : AD M) (l : NativeFair M μ) (d : Region M P) (h : Null P) :
    BorelNull μ P := by
  obtain ⟨G,g⟩ := real_choice (P:=fun i => Cost P i) ad
    (fun a b => costD (F:=fun _ => P) (fun _ x => d x) a a b) h
  let F := fun i => OpenAt (entry M G i) i
  have t : ChoiceDef M F := fun i x => openD (entryD (V.const _) i) i x
  let L := ComplementRoster M (roster F)
  let Z := ClopenDiff M (C M) (RosterUnion M L)
  have z : M.mem Z (ActualBorel M) := (actualBorel_sigma M).2.2.1 _
    ((actualBorel_sigma M).2.2.2 L (complementRoster_maps
      (roster_borel t (fun _ => open_borel _ _))))
  have eq (x) : M.mem x Z ↔ M.mem x (C M) ∧ ∀ i, M.mem x (event (F i)) := by
    simp only [Z,L,clopenDiff_spec,rosterUnion_spec,complementRoster_read,roster_read t]
    exact ⟨fun a => ⟨a.1,fun i => byContradiction fun b => a.2 ⟨a.1,i,a.1,b⟩⟩,
      fun a => ⟨a.1,fun ⟨_,i,_,b⟩ => b (a.2 i)⟩⟩
  refine ⟨Z,z,vanishing (fun k => ?_),fun x p => (eq _).mpr
    ⟨(C_spec _).mpr ⟨x,rfl⟩,fun i => (event_at (openR _ _) _).mpr ((g i).2 x p)⟩⟩
  have m := probability_mono l.1 z (open_borel (entry M G k) k)
    (fun x a => ((eq _).mp a).2 k)
  exact fun y v => (capacity_iff l _ _).mp (g k).1 y (m y v)

/-- The completed law and the old fair budget have exactly the same
zero exceptions for every internal event of the original tape space. -/
theorem completed_iff (ad : AD M) (l : NativeFair M μ) (d : Region M P) :
    BorelNull μ P ↔ Null P := ⟨from_borel ad l d,to_borel ad l d⟩

theorem conull_iff (ad : AD M) (l : NativeFair M μ) (d : Region M P) :
    Conull M P ↔ BorelNull μ (fun x => ¬P x) :=
  (conull P).trans (completed_iff ad l (P:=fun x => ¬P x) (fun v => (d v).neg)).symm

end IU882.Coin
