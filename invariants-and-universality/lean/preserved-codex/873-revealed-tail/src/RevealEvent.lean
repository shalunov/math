import RevealPull
/-! Individual correctness tests and their liminf on marked inputs.
All discrete parameters are coordinates of a single graph object. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IURevealed
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4200000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k l : Γ → N M} {x y z : Γ → Real M} {f g : Γ → M.obj}
variable {P G B : M.obj} {C : Real M} {m d r : N M}


def BorelPredictor (P : M.obj) (m r d : N M) :=
  Predictor P m r d ∧
    ∀ i n w v, Event M (fun y => Forecast P y i n w v)

def Core (B : M.obj) (m : N M) :=
  (∀ z, M.mem z B → ∃ x i, i < m ∧ z = mark x i) ∧
  ∀ i, Event M (fun x => OnCore B x i)

theorem local_event {p : Real M → Prop} (t : Test M p) (n : N M)
    (l : ∀ x z, Agree x z n → p x → p z) : Event M p := by
  let H := fun w => lo w = n ∧ ∃ x, InCyl x w ∧ p x
  have d : Tests M (fun w x => H w ∧ InCyl x w) := by
    intro Δ A i x w v
    refine D.and (D.and (w.lo.eq (Num.const _)) ?_) (inCylD v w)
    apply D.exR
    let z := RV.view (V.last A)
    exact (inCylD z w.up).and (t z)
  apply (union_event d (fun w => (event_const M _).and (cyl_event w))).congr
  intro x
  constructor
  · rintro ⟨w,⟨e,z,a,b⟩,q⟩
    exact l z x (by rw [← e];exact a.same q) b
  intro u
  exact ⟨Cyl x n,⟨lo_tab _ _,x,own _ _,u⟩,own _ _⟩

theorem block_local {x y : Real M} (r d n : N M)
    (h : Agree x y (depth r d (S n))) : block r d x n = block r d y n := by
  rw [depth_s] at h
  let a := depth r d n
  let f := fun (z : Real M) j => bit z (plus a j)
  have u (z) : Inside (f z) :=
    graph_exists (bitD (RV.const _) ((Num.const _).add (Num.norm (V.root M))))
  have t (z) : bit (tape (f z)) = f z := by
    funext j;rw [(u z).bit_tape];exact bit_bool _ _
  have v : Agree (tape (f x)) (tape (f y)) d := by
    intro j l
    rw [t,t]
    exact h _ (strictR _ l)
  have e := cyl_eq v
  rw [Cyl,Cyl,t,t] at e
  exact e

theorem tables_event (r d n w v : N M) :
    Event M (fun x => priorWord r d x n = w ∧ block r d x n = v) := by
  refine local_event ?_ (depth r d (S n)) ?_
  · exact fun x => ((prefixD r d x (Num.const n)).eq (Num.const w)).and
      ((blockD r d x (Num.const n)).eq (Num.const v))
  intro x z e p
  have l : depth r d n ≤ depth r d (S n) := by rw [depth_s];exact leP _ _
  exact ⟨(cyl_eq (e.mono l)).symm.trans p.1,(block_local _ _ _ e).symm.trans p.2⟩

theorem correct_event (g : Borel G C) (u : BorelPredictor P m r d) (i n : N M) :
    Event M (fun x => Correct P r d x (obs G x) i n) := by
  let F := fun (a : N M) (x : Real M) =>
    (priorWord r d x n = lo a ∧ block r d x n = hi a) ∧ Forecast P (obs G x) i n (lo a) (hi a)
  have v : Tests M F := fun a x =>
    (((prefixD r d x (Num.const n)).eq a.lo).and ((blockD r d x (Num.const n)).eq a.hi)).and
      (forecastD P (obsV G x) (Num.const i) (Num.const n) a.lo a.hi)
  apply (union_event v (fun a => (tables_event _ _ _ _ _).and ((u.2 _ _ _ _).pull g))).congr
  intro x
  constructor
  · rintro ⟨a,⟨e,l⟩,t⟩
    rwa [Correct,e,l]
  intro h
  exact ⟨cp (priorWord r d x n) (block r d x n),by simp only [F,lo_cp,hi_cp];exact ⟨⟨trivial,trivial⟩,h⟩⟩

theorem tail_event (g : Borel G C) (u : BorelPredictor P m r d) (i k : N M) :
    Event M (fun x => Tail P r d x (obs G x) i k) := by
  apply inter_event (F:=fun n x => k ≤ n → Correct P r d x (obs G x) i n)
  · exact fun n x => ((Num.const k).le n).imp (correctD _ _ _ x (obsV _ x) (Num.const _) n)
  intro n
  by_cases l : k ≤ n
  · exact (correct_event g u i n).congr fun _ => (imp_iff_right l).symm
  exact (event_const M True).congr fun _ => iff_of_true trivial (fun e => (l e).elim)

theorem eventual_event (g : Borel G C) (u : BorelPredictor P m r d) (i : N M) :
    Event M (fun x => Eventually P r d x (obs G x) i) :=
  union_event (F:=fun k x => Tail P r d x (obs G x) i k)
    (fun k x => tailD _ _ _ x (obsV _ x) (Num.const _) k) (tail_event g u i)

theorem eventual_core (g : Borel G C) (u : BorelPredictor P m r d) :
    ∃ B, Core B m ∧ ∀ x y i, Rel G x y →
      (OnCore B x i ↔ i < m ∧ Eventually P r d x y i) := by
  let F := fun z => ∃ (x : Real M) (i : N M), z = mark x i ∧ i < m ∧ Eventually P r d x (obs G x) i
  have t : D (base M) F := by
    apply D.exR;apply D.exN
    let x := (RV.view (V.last (base M))).up
    let i := Num.norm (V.last (base M).up)
    exact ((V.root M).up.up.eq (x.v.ord i.v)).and ((i.lt (Num.const m)).and
      (eventuallyD _ _ _ x (obsV _ x) i))
  obtain ⟨B,v⟩ := sep (markSpace M) t
  have e (x i) : OnCore B x i ↔ i < m ∧ Eventually P r d x (obs G x) i := by
    rw [OnCore,v,and_iff_right (mark_in _ _)]
    constructor
    · rintro ⟨z,j,p,q⟩
      obtain ⟨rfl,rfl⟩ := mark_inj p
      exact q
    exact fun q => ⟨_,_,rfl,q⟩
  refine ⟨B,⟨?_,fun i => ((event_const M _).and (eventual_event g u i)).congr
    (fun x => (e x i).symm)⟩,?_⟩
  · intro z h
    obtain ⟨x,i,rfl,w,_⟩ := ((v z).mp h).2
    exact ⟨x,i,w,rfl⟩
  intro x y i h
  rw [← obs_eq g h,e]
end IURevealed
