import K852Quantiles
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU852FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M}

variable {Y q g s R G : M.obj} {C : Real M}

def point (M : Model.{u}) (q s : M.obj) (a : Real M) := read M q (read M s a.v)

def FibreRelation (M : Model.{u}) (q g s : M.obj) (a b : Real M) :=
  Dominates M q g (point M q s a) (decode b)

theorem relation_exists (g : M.obj)
    (onto : IU851.Surjection M Y q) (small : IU851.CountableFibres M Y q)
    (map : IU851.Into M (IU851.C M) (IU851.C M) s) :
    ∃ R : M.obj, Typed M R ∧ Total M R ∧ ∀ a b, Rel R a b ↔ FibreRelation M q g s a b := by
  obtain ⟨R,t,e⟩ := internalize (P:=FibreRelation M q g s)
    (fun a b => dominatesD _ _ ((V.const q).rd ((V.const s).rd a.v)) (decodeD b))
  refine ⟨R,t,fun a => ?_,e⟩
  have y : M.mem (point M q s a) Y := onto.1.2 _ (map.2 _ ((M.power_spec _ _).mpr a.sub))
  obtain ⟨h,p,d⟩ := diagonal g small y
  obtain ⟨b,r⟩ := encode p
  exact ⟨b,(e a b).mpr (by unfold FibreRelation; rwa [r])⟩

theorem reads_value (code : Borel G C) {a b : Real M} (u : Rel G a b) :
    read M G a.v = b.v := by
  apply pick_spec (p:=M.atPair G a.v) u
  intro z p
  obtain ⟨c,d,e,r⟩ := (code.1 _).mp p
  obtain ⟨i,j⟩ := op_inj (M:=M) e
  rw [j]
  rw [←Real.ext i] at r
  exact code.2.2 a d b ((read_rel code.1).mpr r) u

def chosen (M : Model.{u}) (G : M.obj) (a : Real M) := view M (read M G a.v)
theorem chosen_rel (code : Borel G C) (a : Real M) : Rel G a (chosen M G a) := by
  obtain ⟨b,h⟩ := code.2.1 a
  rwa [chosen,reads_value code h,view_eq]

def coordinate (M : Model.{u}) (G : M.obj) (a : Real M) := decode (chosen M G a)
theorem coordinateD (M : Model.{u}) (G : M.obj) : Observable M (coordinate M G) :=
  fun t => decodeD (RV.view ((V.const _).rd t.v))

/-- Also expose the decoded Baire-valued selection as an exact internal
graph. For every input, the output is itself a graph on the same omega. -/
theorem coordinate_graph (M : Model.{u}) (G : M.obj) :
    ∃ b, Assignment M b ∧ ∀ a : Real M, Graph (coordinate M G a) (read M b a.v) := by
  let F := fun z => coordinate M G (view M z)
  let T := fun z => graphOf (F z)
  have d : FnV (base M) F := coordinateD M G (RV.view (V.root M))
  obtain ⟨b,e⟩ := replace (IU851.C M) ((V.root M).ord d.graph)
  have r (z) (hz : M.mem z (IU851.C M)) : read M b z = T z :=
    IU851.graph_read (P:=fun z => M.mem z (IU851.C M)) (g:=T) e hz rfl
  refine ⟨b,⟨fun z => (e z).trans ?_,fun z hz => ?_⟩,fun a => ?_⟩
  · exact exists_congr fun z => and_congr_right fun hz => by rw [r z hz]
  · rw [r z hz]
    have u : Graph (F z) (T z) := (d.internal z).graph
    rw [u.fun_eq]; exact u
  · rw [r _ ((M.power_spec _ _).mpr a.sub),show T a.v = graphOf (coordinate M G a) by
        unfold T F; rw [view_eq]]
    exact (decode_in _).graph

def Miss (M : Model.{u}) (G : M.obj) (h : Fn M) (E : Real M) (a : Real M) :=
  AllOpen E a ∨ ¬EventuallyLE (coordinate M G a) h

theorem common_null (ad : AD M) (G : M.obj) {E : Real M} (e : Small E)
    {h : Fn M} (r : Inside h) (w : Quantiles (coordinate M G) h) :
    ∃ B : Real M, Small B ∧ ∀ a, Miss M G h E a → AllOpen B a := by
  have d : Observable M (coordinate M G) := coordinateD M G
  apply null_code ad (fun x => (allOpenD (RV.const E) x).or
    (eventualD (d x) (FnV.fixed r)).neg)
  intro k
  have p : Thin (AllOpen E) (S k) := ⟨E,e _,fun _ t => t _⟩
  exact p.either (bad_thin ad d r w _)
end IU852FO
