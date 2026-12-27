import RecodeKeys824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed IU824Pick
noncomputable section
namespace Brief824.Degree.ConeMachine
universe u
variable {M : Model.{u}} (h : ZF M.toSets)
variable {Γ : Type u} {A : Ctx M Γ} {a : Γ → Real M} {i : Γ → N M} {s : Γ → M.obj}
variable {H K W E T r f : M.obj} {side : Bool}

def recQuery (H K u : M.obj) (side : Bool) (x : Real M) (n : N M) :=
  ∀ i, i ≤ n → ∃ j, query H K x (playerIndex side i) j ∧
    M.atPair u j.v (bit x (playerIndex side i)).v

theorem recQueryD (H K : M.obj) (side : Bool) (u : V A s) (x : RV A a) (k : Num A i) :
    D A (fun t => recQuery H K (s t) side (a t) (i t)) := by
  apply D.allN
  let n := Num.norm (V.last A)
  apply D.imp (n.le k.up)
  apply D.exN
  let j := Num.norm (V.last A.up)
  let p := positionD side n.up
  exact (queryD H K x.up.up p j).and
    ((j.v.ord (bitD x.up.up p).v).mem u.up.up)

def tableMark (H K : M.obj) (side : Bool) (k : N M) (u : M.obj) :=
  ∃ (x : Real M) (n : N M), k = node (tape (otherStream side x)) (limit side n) ∧
    recQuery H K u side x n ∧ bit x (playerIndex side n) = 1

theorem tableMarkD (H K : M.obj) (side : Bool) (k : Num A i) (u : V A s) :
    D A (fun t => tableMark H K side (i t) (s t)) := by
  apply D.exR
  apply D.exN
  let x := (RV.view (V.last A)).up
  let n := Num.norm (V.last A.up)
  exact (k.up.up.eq (nodeD (otherStreamD side x).tape (limitD side n))).and
    ((recQueryD H K side u.up.up x n).and
      ((bitD x (positionD side n)).eq (Num.const _)))

def tableHit (H K : M.obj) (side : Bool) (k : N M) (r : M.obj) :=
  ∃ u l, nat M.toSets l ∧ M.Map u l M.two ∧ Word.begins M.toSets r l u ∧ tableMark H K side k u

include h
theorem table_opens (d : addresses h W H K) (side : Bool) :
    ∃ p, code M.toSets p ∧ ∀ r, real M.toSets r → ∀ k : N M,
      (eval M.toSets p r r k.v ↔ tableHit H K side k r) := by
  let F := fun x => Chart.part M H (tableMark H K side (asN M x))
  have v : V (base M) F :=
    IU8111DC.TreeGame.partD (P:=fun x => tableMark H K side (asN M x)) (V.const H)
      (tableMarkD H K side (Num.norm (V.root M)).up (V.last _))
  obtain ⟨G,Y,m,b⟩ := donor_map h v M.omega
  obtain ⟨p,c,e⟩ := open_family_code h m
  refine ⟨p,c,?_⟩
  intro r rr k
  rw [e _ _ rr k.ok,b _ k.ok]
  simp only [F,asN_v]
  have z := Chart.part_spec (B:=H) (tableMarkD H K side (Num.const k) (V.root M))
  constructor
  · rintro ⟨u,l,t,nl,g,p'⟩
    exact ⟨u,l,nl,g,p',((z u).mp t).2⟩
  · rintro ⟨u,l,nl,g,p',t⟩
    exact ⟨u,l,(z u).mpr ⟨(d.1 _).mpr ⟨⟨_,nl⟩,g⟩,t⟩,nl,g,p'⟩

theorem table_map (d : addresses h W H K) (side : Bool) (mf : codedMap M.toSets f) :
    ∃ Y, codedMap M.toSets Y ∧ ∀ r, real M.toSets r → ∀ k : N M,
      (bit (streamReal M (M.app Y r)) k = 1 ↔ tableHit H K side k (M.app f r)) := by
  obtain ⟨p,c,e⟩ := table_opens h d side
  obtain ⟨q,v,g⟩ := pullback h c mf mf
  obtain ⟨Y,b⟩ := h.read_function v
  refine ⟨Y,(codedMap_iff _).mpr ⟨q,b⟩,?_⟩
  intro r rr k
  refine Iff.trans ?_ ((b.2.2 _ _ rr k.ok).trans
    ((g _ rr _ k.ok).trans (e _ (Word.image mf.1 rr) k)))
  have l := streamReal_map h (ZF.real_image b rr) k k.ok
  exact ⟨fun a => l.symm.trans (congrArg N.v a),fun a => N.ext (l.trans a)⟩

end Brief824.Degree.ConeMachine
