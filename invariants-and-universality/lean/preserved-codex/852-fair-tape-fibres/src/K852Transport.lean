import K852Series
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU852FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M}

variable {Y W q g s μ coin G : M.obj} {h : Fn M}

/-- A Borel sampling map, stated on the public graphs. Only the
null-preservation consequence is needed for the last step. -/
def Samples (M : Model.{u}) (coin μ s : M.obj) :=
  ∀ U, IU851.Borel M U → IU851.Borel M (IU851.pre M s U) ∧
    read M coin (IU851.pre M s U) = read M μ U

def RepresentsBy (M : Model.{u}) (Y q W μ : M.obj) :=
  IU851.BorelProb M μ ∧ ∀ A, M.sub A Y →
    IU851.CompletedAt M μ (IU851.pre M q A) (IU851.ind M W A)

def OnFibre (M : Model.{u}) (q g : M.obj) (h : Fn M) (y : M.obj) :=
  ∀ t, M.mem t (IU851.fibre M q y) → EventuallyLE (val M (read M g t)) h

def ConullOnFibres (M : Model.{u}) (coin Y q g s : M.obj) (h : Fn M) :=
  ∃ E, IU851.Borel M E ∧ read M coin E = M.empty ∧
    ∀ a : Real M, ¬M.mem a.v E → M.mem (point M q s a) (good M Y q g h) ∧
      OnFibre M q g h (point M q s a)

theorem null_union (law : IU851.BorelProb M coin) {A B : M.obj}
    (a : IU851.Borel M A) (b : IU851.Borel M B)
    (p : read M coin A = M.empty) (q : read M coin B = M.empty) :
    read M coin (IU851.cup M A B) = M.empty := by
  have e := IU851.same_off_null law a (IU851.borel_union a b) b q
    (fun z v => (IU851.mem_cup _ _ _).mpr (.inl v)) (by
      intro z t
      obtain ⟨l,k⟩ := (IU851.mem_compl _ _ _).mp t
      exact ((IU851.mem_cup _ _ _).mp l).resolve_left k)
  exact e.trans p

theorem push_completed (law : IU851.Fair M coin)
    (map : IU851.Into M (IU851.C M) (IU851.C M) s) (r : Inside h)
    (v : ConullOnFibres M coin Y q g s h) (rep : RepresentsBy M Y q W μ)
    (sample : Samples M coin μ s) : M.mem (good M Y q g h) W ∧
      IU851.Often M W (OnFibre M q g h) := by
  let A := good M Y q g h
  have sub : M.sub A Y := fun z m => ((good_iff _ _ _ r z).mp m).1
  have hit : M.mem A W := by
    obtain ⟨E,e,n,w⟩ := v
    obtain ⟨_,U,_,u,_,cover,_,_,z⟩ :=
      (IU851.completion_iff_sandwich rep.1).mp (rep.2 A sub)
    obtain ⟨b,t⟩ := sample U u
    have full : read M coin (IU851.C M) = read M coin (IU851.pre M s U) := by
      apply IU851.same_off_null law.1 b (IU851.borel_space M) e n b.1
      intro x hx
      obtain ⟨a,l⟩ := (IU851.mem_compl _ _ _).mp hx
      apply Classical.byContradiction
      intro m
      let p : Real M := ⟨x,(M.power_spec _ _).mp a⟩
      have y := (w p m).1
      apply l
      apply (IU851.mem_pre _ _ _).mpr
      refine ⟨a,cover _ ((IU851.mem_pre _ _ _).mpr ⟨?_,y⟩)⟩
      exact map.2 _ a
    exact (IU851.mem_ind _ _).mp (z.symm.trans (t.symm.trans (full.symm.trans law.1.one)))
  refine ⟨hit,A,hit,fun y hy t ht => ?_⟩
  obtain ⟨p,e⟩ := (IU851.mem_fibre _ _ _).mp ht
  exact ((good_iff _ _ _ r y).mp hy).2 t p e

/-- Combine the two exceptions as actual internal Borel sets. -/
theorem conull_of_selection (law : IU851.Fair M coin)
    (onto : IU851.Surjection M Y q)
    (map : IU851.Into M (IU851.C M) (IU851.C M) s)
    {C E : Real M} (c : Borel G C) (e : Small E)
    (sel : ∀ a, ¬AllOpen E a → FibreRelation M q g s a (chosen M G a))
    (r : Inside h) (w : LawQuantiles M coin G h) : ConullOnFibres M coin Y q g s h := by
  obtain ⟨a,p⟩ := small_null law e
  obtain ⟨b,t⟩ := law_exception law c r w
  refine ⟨_,IU851.borel_union a b,null_union law.1 a b p t,fun x u => ?_⟩
  rw [IU851.mem_cup,mem_real (P:=AllOpen E) (fun y => allOpenD (RV.const _) y),
    mem_real (failR _ r)] at u
  have z := sel x (fun l => u (.inl l))
  have v : EventuallyLE (coordinate M G x) h := not_not.mp (fun l => u (.inr l))
  have d : Dominates M q g (point M q s x) h :=
    fun _ a e => eventual_trans (z _ a e) v
  have y : M.mem (point M q s x) Y := onto.1.2 _ (map.2 _ ((M.power_spec _ _).mpr x.sub))
  refine ⟨(good_iff _ _ _ r _).mpr ⟨y,d⟩,fun t ht => ?_⟩
  obtain ⟨p,l⟩ := (IU851.mem_fibre _ _ _).mp ht
  exact d t p l
end IU852FO
