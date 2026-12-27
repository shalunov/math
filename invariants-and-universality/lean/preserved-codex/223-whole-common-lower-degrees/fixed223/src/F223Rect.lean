import F223Edges
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
variable {X Y' E' : N M → Prop} {i' j' a₀ b₀ l t₀ s : N M} {f g p q : Fn M}

/-- Internal sums of products, via the cardinality of the set of
triples consisting of an index and a point in its rectangle. -/
def Rect (X : N M → Prop) (f g : Fn M) (t : N M) :=
  X (lo t) ∧ lo (hi t) < f (lo t) ∧ hi (hi t) < g (lo t)

theorem rectD (e : LocalPred M X) (u : Inside f) (v : Inside g) :
    LocalPred M (Rect X f g) :=
  fun i => (e i.lo).and ((i.hi.lo.lt ((FnV.fixed u).call i.lo)).and
    (i.hi.hi.lt ((FnV.fixed v).call i.lo)))

theorem bound_cp (h : a₀ < m) (k : b₀ < n) : cp a₀ b₀ < cp m n :=
  cp_lt (tll (strictR a₀ k) (monoL n (.inr h)))

theorem rect_card (e : LocalPred M X) (a : Bounded X) (u : Inside f) (v : Inside g) :
    IU821FO.Card (Rect X f g) (count (Rect X f g)) := by
  obtain ⟨j,b⟩ := a
  obtain ⟨k,z⟩ := finite_bound u j
  obtain ⟨r,y⟩ := finite_bound v j
  apply counted (rectD e u v)
  refine ⟨cp j (cp k r),fun i h => ?_⟩
  have d := b _ h.1
  have l := bound_cp d (bound_cp (tll h.2.1 (z _ d)) (tll h.2.2 (y _ d)))
  rwa [unpair,unpair] at l

def turn (i : N M) := cp (lo i) (cp (hi (hi i)) (lo (hi i)))
theorem turn_inside (M : Model.{u}) : Inside (turn (M:=M)) := by
  let i := Num.norm (V.root M)
  exact graph_exists (i.lo.cp (i.hi.hi.cp i.hi.lo))

theorem turn_turn (i : N M) : turn (turn i) = i := by
  simp only [turn,lo_cp,hi_cp,unpair]

theorem turn_inj (e : turn i' = turn j') : i' = j' :=
  (turn_turn _).symm.trans ((congrArg turn e).trans (turn_turn _))

theorem turned (h : Rect X f g i') : Rect X g f (turn i') := by
  simp only [turn,Rect,lo_cp,hi_cp]
  exact ⟨h.1,h.2.2,h.2.1⟩

theorem turn_card (a : IU821FO.Card (Rect X f g) m) : IU821FO.Card (Rect X g f) m := by
  apply a.map (turn_inside _) (fun _ _ _ _ => turn_inj)
  intro t
  exact ⟨fun k => ⟨_,turned k,turn_turn _⟩,fun ⟨_,h,e⟩ => e ▸ turned h⟩

def front (t : N M) := if hi (hi t) ≤ lo (hi t) then cp 0 t else cp 1 t
def rear (t : N M) := if hi (hi t) < lo (hi t) then cp 0 (turn t) else cp 1 (turn t)

theorem front_inside (M : Model.{u}) : Inside (front (M:=M)) := by
  let i := Num.norm (V.root M)
  exact graph_exists (Num.cond (i.hi.hi.le i.hi.lo) ((Num.const _).cp i) ((Num.const _).cp i))

theorem rear_inside (M : Model.{u}) : Inside (rear (M:=M)) := by
  let i := Num.norm (V.root M)
  let t := (FnV.fixed (turn_inside M)).call i
  exact graph_exists (Num.cond (i.hi.hi.lt i.hi.lo) ((Num.const _).cp t) ((Num.const _).cp t))

theorem different (i j : N M) : front i ≠ rear j := by
  intro k
  unfold front rear at k
  split at k <;> split at k
  · rename_i h v
    rw [(cp_inj k).2,turn,hi_cp,hi_cp,lo_cp] at h
    exact nlt h v
  · exact nz (cp_inj k).1.symm
  · exact nz (cp_inj k).1
  rename_i h v
  rw [(cp_inj k).2,turn,hi_cp,hi_cp,lo_cp] at h
  exact h ((total _ _).resolve_right v)

theorem two_rectangles (a : IU821FO.Card (Rect X f g) m)
    (b : IU821FO.Card (Rect X f f) n) (c : IU821FO.Card (Rect X g g) l) :
    plus m m ≤ plus n l := by
  let Y := fun x => ∃ i, Rect X f g i ∧ (front i = x ∨ rear i = x)
  have u : IU821FO.Card Y (plus m m) := by
    apply twice a (front_inside _) (rear_inside _) _ _
      (fun i j _ _ => different i j) (fun _ => Iff.rfl)
    · intro i j _ _ k
      unfold front at k
      split at k <;> split at k <;> exact (cp_inj k).2
    intro i j _ _ k
    unfold rear at k
    split at k <;> split at k <;> exact turn_inj (cp_inj k).2
  have z : IU821FO.Card
      (fun t => endpoint (Rect X f f) 0 t ∨ endpoint (Rect X g g) 1 t) (plus n l) :=
    (endpoint_card b 0).add (endpoint_card c 1)
      (fun _ a b => nz (b.1.symm.trans a.1)) (fun _ => Iff.rfl)
  apply u.subset z
  rintro _ ⟨i,⟨a,b,c⟩,rfl|rfl⟩
  · unfold front
    split
    next h =>
      left
      simp only [endpoint,lo_cp,hi_cp,true_and]
      exact ⟨a,b,llt h b⟩
    next h =>
      right
      simp only [endpoint,lo_cp,hi_cp,true_and]
      exact ⟨a,trans ((total _ _).resolve_left h) c,c⟩
  unfold rear
  split
  next h =>
    left
    simp only [endpoint,turn,Rect,lo_cp,hi_cp,true_and]
    exact ⟨a,trans h b,b⟩
  next h =>
    right
    simp only [endpoint,turn,Rect,lo_cp,hi_cp,true_and]
    exact ⟨a,c,llt ((total _ _).resolve_right h) c⟩

end IU223FO.Fixed
