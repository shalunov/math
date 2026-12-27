import I8111Threads

/-! Recover the original typed bonding covers at every internal index. The fixed-depth histories form a stabilizing diagram. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Tower
universe u
variable {M : Model.{u}}
open Classical Internal
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T T₀ T₁ : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}

variable {R S₀ S₁ : Γ → Tree M} {ι : Γ → N M}
variable {E Z : M.obj}

variable {Φ : N M → M.obj → Prop} {π : N M → M.obj → M.obj}


theorem atD (A : M.obj) (m : Num C i) : V C (fun t => atRow A (i t)) :=
  (V.const A).rd m.v
theorem stageD (A : M.obj) (m : Num C i) : TV C (fun t => stage A (i t)) := treeD (atD A m)
theorem edgeD (A : M.obj) (m : Num C i) : V C (fun t => edge A (i t)) := linkD (atD A m.s)

def arrow (A : M.obj) (i : N M) := firstObj M (edge A i)
def bonding (A : M.obj) (r : Prop) (i : N M) :=
  chooseSide M r (firstObj M (secondObj M (edge A i))) (secondObj M (secondObj M (edge A i)))

theorem arrowD (A : M.obj) (m : Num C i) : V C (fun t => arrow A (i t)) :=
  IU8111.fstD (edgeD A m)
theorem bondingD (A : M.obj) (r : Prop) (m : Num C i) : V C (fun t => bonding A r (i t)) := by
  by_cases b : r
  · simp only [bonding,chooseSide,ite_eq_left b]; exact IU8111.fstD (IU8111.sndD (edgeD A m))
  simp only [bonding,chooseSide,ite_eq_right b]
  exact IU8111.sndD (IU8111.sndD (edgeD A m))

theorem System.linked (d : System T k E A) (i : N M) :
    ∃ c : Cover (stage A (S i)) (stage A i), Anchored c (plus k i) ∧
      arrow A i = c.node ∧ ∀ r, bonding A r i = c.table r := by
  have h := (d.next i).2.1
  rw [d.numbered] at h
  obtain ⟨c,e,m⟩ := (valid_level _ _ _ _).mp h
  refine ⟨c,m,?_,fun r => ?_⟩
  · exact (congrArg (firstObj M) e).trans c.unpack.1
  change edge A i = c.code at e
  unfold bonding
  rw [e,c.unpack.2.1,c.unpack.2.2]
  rfl

theorem System.projection (d : System T k E A) (i : N M) :
    Projection (stage A (S i)) (stage A i) (arrow A i) := by
  obtain ⟨c,_,a,_⟩ := d.linked i
  rw [a]
  exact c.projection

theorem System.levels (d : System T k E A) (r : Prop) (i : N M) :
    Levels (stage A (S i)) (stage A i) r (bonding A r i) := by
  obtain ⟨c,_,_,a⟩ := d.linked i
  rw [a]
  exact c.levels r

def Fibre (A : M.obj) (n i : N M) (x : M.obj) :=
  M.mem x (stage A i).nodes ∧ depth (stage A i) x = n
def lower (A : M.obj) (i : N M) (x : M.obj) := read M (arrow A i) x
def Nodes (A : M.obj) (n : N M) := Thread (Fibre A n) (lower A)

theorem fibreD (A : M.obj) (m : Num C i) (b : Num C ι) (h : V C u) :
    D C (fun t => Fibre A (i t) (ι t) (u t)) :=
  (h.mem (stageD A b).nodes).and (((stageD A b).depth h).eq m)
theorem lowerD (A : M.obj) : Operation M (lower A) := fun i x => (arrowD A i).rd x

theorem nodesD (A : M.obj) (m : Num C i) (h : V C u) : D C (fun t => Nodes A (i t) (u t)) := by
  apply D.and
  · unfold ExactSeq; fo
  apply D.allN
  let n := Num.norm (V.last C)
  exact (fibreD A m.up n (h.up.rd n.v)).and (((arrowD A n).rd (h.up.rd n.s.v)).eq (h.up.rd n.v))

theorem System.diagram (d : System T k E A) (l : n ≤ plus k m) :
    Diagram (Fibre A n) (lower A) m := by
  refine ⟨fun i x => fibreD A (Num.const _) i x,lowerD A,?_,?_⟩
  · intro i y t
    exact ⟨(d.projection i).maps.2 _ t.1,((d.projection i).length _ t.1).trans t.2⟩
  intro i u x t
  obtain ⟨c,a,b,_⟩ := d.linked i
  obtain ⟨z,v,e,j⟩ := a.1 _ t.1 (by rw [t.2]; exact ll l (monoR k u))
  unfold lower
  rw [b]
  exact ⟨z,⟨v,by rw [← c.projection.length _ v,e,t.2]⟩,e,fun _ w => j _ w.1⟩

end IU8111DC.TreeGame.Challenge.Tower
