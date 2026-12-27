import IU883Invariant
open IU16410 IU823FO IU823FO.Machine IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
universe u
namespace IU883.Global
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l : Γ → N M} {a b : Γ → Real M} {f g : Γ → M.obj}
variable {x y z w : Real M} {p n m r s t : N M} {F G : M.obj}

variable {P Q : Event M} {U V' : Real M → Real M}

/-- Serialize the finite instruction tree as an internal number. Branches
at a countable union are supplied by the index, never by an external list. -/
def shape (M : Model.{u}) : Form → N M
  | .basic => cp 0 0
  | .neg b => cp (S 0) (shape M b)
  | .meet b d => cp (S (S 0)) (cp (shape M b) (shape M d))
  | .union b => cp (S (S (S 0))) (shape M b)

theorem shapes (M : Model.{u}) (b d : Form) (e : shape M b = shape M d) : b = d := by
  have pc (i j k l : N M) : cp i j = cp k l ↔ i = k ∧ j = l :=
    ⟨cp_inj, by rintro ⟨rfl,rfl⟩; rfl⟩
  have sc (i j : N M) : S i = S j ↔ i = j := ⟨injS,congrArg S⟩
  induction b generalizing d <;> cases d <;>
    simp only [shape,pc,sc,sn,Ne.symm (sn _),true_and,false_and] at e
  · rfl
  · exact congrArg Form.neg (by solve_by_elim)
  · obtain ⟨a',b'⟩ := e; congr 1 <;> solve_by_elim
  · exact congrArg Form.union (by solve_by_elim)

def Header (b : Form) (r : Real M) :=
  ∀ i : N M, M.mem i.v (evenPart r).v ↔ i = shape M b

/-- One real carries both the syntax and all cylinder lists. -/
def Code (r : Real M) (P : Event M) :=
  ∃ b, Header b r ∧ ∀ i x, P i x ↔ Eval b (oddPart r) i x

theorem Code.unique {r : Real M} (h : Code r P) (k : Code r Q) : P = Q := by
  obtain ⟨b,t',e⟩ := h
  obtain ⟨d,s',f'⟩ := k
  obtain rfl := shapes M b d ((s' _).mp ((t' _).mpr rfl))
  exact funext fun i => funext fun x => propext ((e i x).trans (f' i x).symm)

theorem Borel.pack (h : Borel P) : ∃ r, Code r P := by
  obtain ⟨b,c,e⟩ := h
  let n := shape M b
  let t : Real M := ⟨M.pair n.v n.v,fun z u => by
    have j : z = n.v := ((M.pair_spec _ _ _).mp u).elim id id
    rw [j]; exact n.ok⟩
  refine ⟨join t c,b,fun i => ?_,?_⟩
  · rw [(Causal.parts _ _).1]
    change M.mem i.v (M.pair n.v n.v) ↔ _
    rw [M.pair_spec,or_self]
    exact ⟨N.ext,congrArg N.v⟩
  · rwa [(Causal.parts _ _).2]

theorem Code.borel {r : Real M} (h : Code r P) : Borel P :=
  let ⟨b,_,k⟩ := h
  ⟨b,_,k⟩

/-- Arbitrary internal lists of open rectangles, uniformly in their index.
A single real codes the entire family of inverse images. -/
def OpenPre (U V' : Real M → Real M) (O : Real M) : Event M :=
  fun i x => ∃ j, M.mem (cp i j).v O.v ∧ Cylinder (lo j) (U x) ∧ Cylinder (hi j) (V' x)

theorem open_code (h : Rectangles U V') (O : Real M) : ∃ r, Code r (OpenPre U V' O) := by
  have m' : Borel (fun (n : N M) _ => M.mem n.v O.v) := by
    apply Borel.basic
    · intro Δ B j z h' _; exact h'.v.mem (V.const _)
    · exact fun _ _ e => ⟨0,fun _ _ => e⟩
  unfold Rectangles at h
  apply Borel.pack
  apply (m'.and h.right).any.congr
  intro i x; simp only [OpenPre,hi_cp]

def PackedGraph (M : Model.{u}) (H : M.obj) : Event M := fun _ t =>
  M.mem (M.ordered (evenPart t).v
    (M.ordered (evenPart (oddPart t)).v (oddPart (oddPart t)).v)) H

/-- Read the Borel graph on a supplied triple of actual reals. -/
theorem graph_read {H : M.obj} (h : PairGraph M H U V') (x y z : Real M) (i : N M) :
    PackedGraph M H i (join x (join y z)) ↔ y = U x ∧ z = V' x := by
  unfold PackedGraph
  rw [(Causal.parts _ _).1,(Causal.parts _ _).2,(Causal.parts _ _).1,
    (Causal.parts _ _).2,h.1]
  constructor
  · rintro ⟨w',p'⟩
    obtain ⟨a',d'⟩ := op_inj p'
    obtain ⟨j',k'⟩ := op_inj d'
    rw [Real.ext a']; exact ⟨Real.ext j',Real.ext k'⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨_,rfl⟩

end IU883.Global
