import K852Mass
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU852FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M}
open IU851 (times UnitValue Adds)
local infixl:70 " ⊗ " => prod
local infixl:65 " ⊞ " => plus
variable {E : Real M} {k : N M} {μ : M.obj}

theorem open_measurable (E : Real M) (k : N M) :
    IU851.Borel M (event (OpenAt E k)) :=
  measurable_union (F:=stage E k) (fun n a => stageD (RV.const _) (Num.const _) n a)
    (fun _ => local_measurable (stageR _ _ _) (stageL _ _ _)) (openR E k)
    (fun a => covered E a k)

theorem measurable_all (E : Real M) : IU851.Borel M (event (AllOpen E)) := by
  let F := fun i a => ¬OpenAt E i a
  let P := fun a => ¬AllOpen E a
  have d : ChoiceDef M F := fun i a => (openD (RV.const _) i a).neg
  have u : Region M P := fun a => (allOpenD (RV.const _) a).neg
  have m := measurable_union d (fun i => measurable_neg (openR _ _) (open_measurable E i))
    u (by intro a; unfold P F AllOpen; exact not_forall)
  have r : (fun a => ¬P a) = AllOpen E := by funext a; exact propext not_not
  have t := measurable_neg u m
  rwa [r] at t

/-- The public cardinal bound for each row implies the cut bound
on the same row for *every* fair probability in the public interface. -/
theorem open_upper (law : IU851.Fair M μ) (e : Bound E k) :
    Upper M (read M μ (event (OpenAt E k))) 1 (pow k) := by
  have d : ChoiceDef M (stage E k) := fun n a => stageD (RV.const _) (Num.const _) n a
  obtain ⟨s,t,r⟩ := event_seq d
  have seq : IU851.Seq M (IU851.Borel M) s :=
    ⟨t,fun i => by rw [r]; exact local_measurable (stageR _ _ _) (stageL _ _ _)⟩
  have inc : IU851.Increasing M s := by
    intro i j l z
    rw [r,r,mem_event (stageR _ _ _),mem_event (stageR _ _ _)]
    exact fun h => ⟨h.1,stage_mono l _ h.2⟩
  intro a b nb h
  obtain ⟨n,z⟩ := (law.1.cont _ _ seq inc (unites d r (openR E k)
    (fun x => covered E x k)) a b nb).mp h
  rw [r] at z
  have u := local_upper law (stageR E k n) (stageL _ _ _) a b nb z
  change a ⊗ pow n < charge E k n ⊗ b at u
  have p := mulLt u (pow_pos k)
  rw [mulSwap,mulSwap (charge E k n),mulPow (charge _ _ _)] at p
  have q := tll p (mulLe ((bound_iff _ _).mp e n) b)
  rw [mulC (pow n) b] at q
  rw [oneMul]
  exact mulDrop q

theorem below_cover (law : IU851.BorelProb M μ) {A B : M.obj}
    (a : IU851.Borel M A) (b : IU851.Borel M B) (s : M.sub A B)
    {u v : N M} (p : Upper M (read M μ B) u v) : Upper M (read M μ A) u v :=
  upper_sub p (law.values _ a) (law.values _ (IU851.borel_diff b a)) (IU851.split_add law a b s)

theorem small_null (law : IU851.Fair M μ) (e : Small E) :
    IU851.Borel M (event (AllOpen E)) ∧ read M μ (event (AllOpen E)) = M.empty := by
  have m := measurable_all E
  refine ⟨m,Classical.byContradiction ?_⟩
  intro nz
  have v := law.1.values _ m
  obtain ⟨a,b,p,q⟩ := below_pos v nz
  have s : M.sub (event (AllOpen E)) (event (OpenAt E b)) := by
    intro z
    rw [mem_event (P:=AllOpen E) (fun x => allOpenD (RV.const _) x),mem_event (openR E b)]
    exact fun h => ⟨h.1,h.2 _⟩
  have t := below_cover law.1 m (open_measurable E b) s (open_upper law (e b)) a b
    (Ne.symm (ne_of_lt (trans q (below_lt v p)))) p
  have l := mulLe (Sle.mpr q) (pow b)
  change 1 ⊗ pow b ≤ _ at l
  rw [oneMul] at t l
  exact nlt (le_of_lt (pow_grows b)) (llt l t)

theorem thin_in_law {P : Real M → Prop} (law : IU851.Fair M μ) (p : Thin P k) :
    ∃ A, IU851.Borel M A ∧ Upper M (read M μ A) 1 (pow k) ∧
      ∀ a : Real M, P a → M.mem a.v A := by
  obtain ⟨B,u,v⟩ := p
  exact ⟨_,open_measurable B k,open_upper law u,fun a h => (mem_real (openR _ _) a).mpr (v a h)⟩
end IU852FO
