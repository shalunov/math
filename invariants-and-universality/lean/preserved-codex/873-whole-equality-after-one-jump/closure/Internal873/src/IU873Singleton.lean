import IU873Projection
import IU873Lift
/-! The one-row target is the exact evaluation pushforward. The H test is
on all subsets in the model. Both laws assign full mass to their carrier
and exclude the empty set. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}


def rowSlots (j : N M) : Slots M where
  f := cp j
  g := hi
  hf := graph_exists ((Num.const j).cp (Num.norm (V.root M)))
  hg := graph_exists (Num.norm (V.root M)).hi
  back := hi_cp j

theorem row_sample (j : N M) (a : Real M) :
    IU881.row M a j = (rowSlots j).sample a := by
  apply Real.by_bit
  intro i
  rw [Slots.sample_bit]
  change bit _ _ = bit a (cp j i)
  simp only [bit,row_spec]

theorem row_fair (j : N M) (P : Real M → Prop) :
    Fair M (fun a => P (IU881.row M a j)) ↔ Fair M P := by
  simp only [row_sample]
  exact (rowSlots j).fair_equiv P

theorem target_coordinate (b : Real M) (B : M.obj) (h : M.sub B (degrees M)) :
    M.mem B (translated b) ↔
    M.mem (pull M (vectors M (1 : N M).v) (atZero M) B)
      (coins M (1 : N M).v (single b)) := by
  rw [mem_translated,and_iff_right h,single_pull]
  exact (row_fair 0 (fun a => M.mem (degree (join b a)) B)).symm

theorem singleton_pushforward (b : Real M) :
    lists M (1 : N M).v (single b) ∧ ImageLaw (1 : N M).v (single b) (atZero M) b :=
  ⟨single_lists b,atZero_maps M,fun B h => (target_coordinate b B h).symm⟩

theorem target_as_set (b : Real M) :
    translated b = IU881.cut M (M.power (degrees M)) fun B =>
      M.mem (pull M (vectors M (1 : N M).v) (atZero M) B)
        (coins M (1 : N M).v (single b)) := by
  apply M.ext
  intro B
  rw [mem_cut _ ?_,M.power_spec]
  · exact ⟨fun h => ⟨((mem_translated _ _).mp h).1,
      (target_coordinate b B ((mem_translated _ _).mp h).1).mp h⟩,
      fun ⟨u,v⟩ => (target_coordinate b B u).mpr v⟩
  unfold pull
  apply V.mem _ (V.const _)
  apply vcut (V.const _)
  exact ((V.const _).rd (V.last _)).mem (V.root M).up

theorem target_proper (b : Real M) :
    M.sub (translated b) (M.power (degrees M)) ∧
    M.mem (degrees M) (translated b) ∧ ¬ M.mem M.empty (translated b) := by
  refine ⟨fun B h => (M.power_spec _ _).mpr ((mem_translated b B).mp h).1,
    (mem_translated _ _).mpr ⟨fun _ => id,fair_mono (fair_true M) fun _ _ => in_degrees _⟩,?_⟩
  intro h
  obtain ⟨_,t⟩ := fair_nonempty ((mem_translated _ _).mp h).2
  exact M.empty_spec _ t

theorem coins_proper (I a : M.obj) :
    M.sub (coins M I a) (M.power (vectors M I)) ∧ M.mem (vectors M I) (coins M I a) ∧
    ¬ M.mem M.empty (coins M I a) := by
  refine ⟨fun B h => (M.power_spec _ _).mpr ((mem_coins _ _ _).mp h).1,
    (mem_coins _ _ _).mpr ⟨fun _ => id,fair_mono (fair_true M) fun _ _ => vector_in _ _ _⟩,?_⟩
  intro h
  obtain ⟨_,t⟩ := fair_nonempty ((mem_coins _ _ _).mp h).2
  exact M.empty_spec _ t

def Below (x : Real M) (d : M.obj) :=
  ∀ y : Real M, degree y = d → TLe x y

theorem below_iff (x y : Real M) : Below x (degree y) ↔ TLe x y :=
  ⟨fun h => h y rfl,fun h _ t => h.trans ((degree_eq _ _).mp t).2⟩

theorem belowD {f : Γ → M.obj} (u : RV A x) (v : V A f) :
    D A (fun t => Below (x t) (f t)) := by
  apply IU881.allR
  let y := RV.view (V.last A)
  exact ((V.degree y).eq v.up).imp (D.TLe u.up y)

theorem base_below_output {I a H : M.obj} {b : Real M} (h : ImageLaw I a H b) :
    Fair M (fun z => Below b (output I a H z)) := by
  let T := IU881.cut M (degrees M) (Below b)
  have e (d) : M.mem d T ↔ M.mem d (degrees M) ∧ Below b d :=
    mem_cut _ (belowD (RV.const _) (V.root _)) _
  have u := ((image_iff _ _ _ _).mp h).2 T (fun d t => ((e d).mp t).1)
  apply fair_mono (u.mpr (fair_mono (fair_true M) (fun z _ =>
    (e _).mpr ⟨in_degrees _,(below_iff _ _).mpr (join_l b z)⟩)))
  exact fun _ t => ((e _).mp t).2

theorem matched_parameter_below {I a H : M.obj} {b : Real M} (h : ImageLaw I a H b)
    (x : Real M) (l : TLe x b) : Fair M (fun z => Below x (output I a H z)) :=
  fair_mono (base_below_output h) (fun _ t y e => l.trans (t y e))

end IU873
