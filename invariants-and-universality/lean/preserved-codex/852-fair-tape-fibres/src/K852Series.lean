import K852Law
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
variable {G μ : M.obj} {C : Real M} {h : Fn M}

theorem windowV (G : M.obj) (r : Inside h) (u : Num A i) (v : Num A j) :
    V A (fun a => event (Window M G h (i a) (j a))) := by
  let F := fun n => Window M G h (lo n) (hi n)
  have d : ChoiceDef M F := fun n x => windowD G r n.lo n.hi x
  simpa only [F,lo_cp,hi_cp] using eventD d (u.cp v)

theorem window_upper (law : IU851.Fair M μ) (c : Borel G C) (r : Inside h)
    (q : LawQuantiles M μ G h) (i : N M) :
    ∀ k, Upper M (read M μ (event (Window M G h k i))) 1 (pow (S k)) := by
  apply D.ind (r:=fun i => ∀ k, Upper M (read M μ (event (Window M G h k i))) 1 (pow (S k)))
    _ _ _ i
  · apply D.allN
    let k := Num.norm (V.last (base M))
    exact upperD ((V.const μ).rd (windowV G r k (Num.norm (V.root M)).up)) (Num.const 1)
      (stretchD (Num.const _) k.s)
  · intro k
    have z : event (Window M G h k 0) = M.empty := by
      apply M.ext; intro z
      rw [mem_event (winR G r k 0)]
      exact iff_of_false (fun ⟨_,n,l,t,_⟩ => nlt l (by rwa [p0] at t)) (M.empty_spec _)
    rw [z,law.1.zero]
    exact fun _ _ _ t => (IU851.lower_zero _ _ t).elim
  · intro j ih k
    apply upper_either law.1 (fun x => overD G r (Num.const k) x)
      (winR G r (S k) j) (winR G r k (S j))
      (measurable_above c _ _) (window_borel c r _ _) _ (q k).1 (ih (S k))
    intro a
    unfold Window
    rw [ps,sp]
    constructor
    · rintro ⟨n,e,p,t⟩
      rcases e with rfl|l
      · exact .inl t
      exact .inr ⟨n,Sle.mpr l,p,t⟩
    · rintro (x|⟨n,e,p,t⟩)
      · exact ⟨k,refl _,ltS.mpr (leP _ _),x⟩
      exact ⟨n,le_of_lt (Sle.mp e),p,t⟩

/-- Internal continuity from below moves the geometric estimate
from finite windows to their entire union. -/
theorem law_series (law : IU851.Fair M μ) (c : Borel G C) (r : Inside h)
    (q : LawQuantiles M μ G h) (k : N M) :
    BSet (Later M G h k) ∧ Upper M (read M μ (event (Later M G h k))) 1 (pow (S k)) := by
  have d : ChoiceDef M (Window M G h k) := fun i x => windowD G r (Num.const k) i x
  have u : Region M (Later M G h k) := fun x => laterD G r (Num.const k) x
  have e (a) : Later M G h k a ↔ ∃ i, Window M G h k i a := by
    constructor
    · rintro ⟨n,l,p⟩
      exact ⟨S n,n,l,tll (next _) (leQ _ _),p⟩
    exact fun ⟨_,n,l,_,p⟩ => ⟨n,l,p⟩
  refine ⟨measurable_union d (window_borel c r k) u e,?_⟩
  obtain ⟨s,t,w⟩ := event_seq d
  have seq : IU851.Seq M (IU851.Borel M) s :=
    ⟨t,fun i => by rw [w]; exact window_borel c r _ _⟩
  have inc : IU851.Increasing M s := by
    intro i j l z
    rw [w,w,mem_event (winR G r _ _),mem_event (winR G r _ _)]
    exact fun ⟨a,n,b,v,g⟩ => ⟨a,n,b,tll v (monoR _ l),g⟩
  intro a b nb g
  obtain ⟨i,v⟩ := (law.1.cont _ _ seq inc (unites d w u e) a b nb).mp g
  rw [w] at v
  exact window_upper law c r q i k _ _ nb v

def UnboundedAt (M : Model.{u}) (G : M.obj) (h : Fn M) (a : Real M) :=
  ¬EventuallyLE (coordinate M G a) h
theorem failR (G : M.obj) (r : Inside h) : Region M (UnboundedAt M G h) :=
  fun x => (eventualD (coordinateD M G x) (FnV.fixed r)).neg

theorem law_exception (law : IU851.Fair M μ) (c : Borel G C) (r : Inside h)
    (q : LawQuantiles M μ G h) :
    BSet (UnboundedAt M G h) ∧ read M μ (event (UnboundedAt M G h)) = M.empty := by
  have e : UnboundedAt M G h = (fun a => ∀ k, Later M G h k a) := by
    funext a; apply propext
    constructor
    · intro z k; apply Classical.byContradiction
      exact fun w => z ⟨k,fun n l => (total _ _).resolve_right (fun v => w ⟨n,l,v⟩)⟩
    rintro w ⟨k,p⟩
    obtain ⟨n,l,v⟩ := w k
    exact nlt (p n l) v
  have m : BSet (UnboundedAt M G h) := by
    rw [e]; exact measurable_allN (laterD G r) (fun k => (law_series law c r q k).1)
  refine ⟨m,Classical.byContradiction ?_⟩
  intro nz
  have v := law.1.values _ m
  obtain ⟨a,b,p,u⟩ := below_pos v nz
  obtain ⟨borel,z⟩ := law_series law c r q b
  have s : M.sub (event (UnboundedAt M G h)) (event (Later M G h b)) := by
    intro x
    rw [mem_event (failR _ r),mem_event (P:=Later M G h b) (fun a => laterD G r (Num.const _) a)]
    rw [e]
    exact fun t => ⟨t.1,t.2 b⟩
  have t := below_cover law.1 m borel s z a b
    (Ne.symm (ne_of_lt (trans u (below_lt v p)))) p
  have l : 1 ⊗ pow (S b) ≤ a ⊗ pow (S b) := mulLe (Sle.mpr u) _
  rw [oneMul] at t l
  exact nlt (le_of_lt (trans (next _) (pow_grows (S b)))) (llt l t)
end IU852FO
