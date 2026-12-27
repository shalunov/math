import D8111Basis

/-! An internal real labels every string. The live tree is pruned at
cylinder leaves and has just child zero at a complement. A union
has all children. Well-foundedness quantifies over internal sets. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

def tag (r : Real M) (w : N M) := pick 0 (Mark r w)
def active (l i : N M) := lo l = 0 ∨ lo l = 1 ∧ i = 0
def Well (r : Real M) :=
  ∀ X : M.obj, (∀ w : N M, (∀ i, active (tag r w) i → M.mem (child w i).v X) →
    M.mem w.v X) → ∀ w : N M, M.mem w.v X

theorem tagD (r : RV A x) (w : Num A i) :
    Num A (fun u => tag (x u) (i u)) :=
  Num.pick (r:=fun u => Mark (x u) (i u)) (markD r.up w.up (Num.norm (V.last A)))
theorem activeD (l : Num A i) (m : Num A j) :
    D A (fun u => active (i u) (j u)) := by unfold active; fw
theorem wellD (r : RV A x) : D A (fun u => Well (x u)) := by
  apply D.all
  let X := V.last A
  let w := Num.norm (V.last A.up)
  let v := w.v.mem X.up
  apply D.imp
  case v => apply D.allN; exact v
  apply D.allN
  apply D.imp _ v
  apply D.allN
  let m := Num.norm (V.last A.up.up)
  exact (activeD (tagD r.up.up.up w.up) m).imp ((childD w.up m).v.mem X.up.up)

def Internal (P : N M → Prop) := D (base M) (fun z => P (asN M z))
theorem internal_set {P : N M → Prop} (p : Internal P) :
    ∃ X : M.obj, ∀ n : N M, M.mem n.v X ↔ P n := by
  obtain ⟨X,e⟩ := sep M.omega p
  exact ⟨X,fun n => by rw [e,asN_v,and_iff_right n.ok]⟩

variable {r : Real M}
theorem Well.induct (h : Well r) {P : N M → Prop} (p : Internal P)
    (step : ∀ w, (∀ i, active (tag r w) i → P (child w i)) → P w) (w : N M) : P w := by
  obtain ⟨X,e⟩ := internal_set p
  exact (e w).mp (h X (fun v s => (e v).mpr (step v (fun i u => (e _).mp (s i u)))) w)

theorem make_tag (f : Fn M) (d : Inside f) : ∃ r : Real M, ∀ w, tag r w = f w := by
  let n := Num.norm (V.root M)
  obtain ⟨r,e⟩ := mark_set (fun i j => j = f i) (n.hi.eq ((FnV.fixed d).call n.lo))
  exact ⟨r,fun w => pick_spec (p:=Mark r w) ((e _ _).mpr rfl) (fun j => (e w j).mp)⟩

def unionTag (M : Model.{u}) := cp (0 : N M) 0
def compTag (M : Model.{u}) := cp (1 : N M) 0
def leafTag (k : N M) := cp (S (1 : N M)) k

def Graft (r : Real M) (l : N M) (F : N M → Real M) :=
  (∀ w, lo w = 0 → tag r w = l) ∧
    ∀ w, lo w ≠ 0 → tag r w = tag (F (first w)) (dropW w)
def ListIn (F : N M → Real M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M}, Num A i → RV A (fun u => F (i u))
theorem graft_exists (l : N M) {F : N M → Real M} (d : ListIn F) :
    ∃ r, Graft r l F := by
  let f := fun w => if lo w = 0 then l else tag (F (first w)) (dropW w)
  let n := Num.norm (V.root M)
  have u : Inside f := graph_exists (Num.cond (n.lo.eq (Num.const 0)) (Num.const l)
    (tagD (d (firstD n)) (dropD n)))
  obtain ⟨q,h⟩ := make_tag f u
  exact ⟨q,fun w t => (h w).trans (ite_eq_left t),fun w t => (h w).trans (ite_eq_right t)⟩

variable {l : N M} {F : N M → Real M}
theorem Graft.well (e : Graft r l F) (h : ∀ i, Well (F i)) : Well r := by
  intro X step
  have below (j : N M) : ∀ v : N M, ∀ w : N M,
      lo w ≠ 0 → first w = j → dropW w = v → M.mem w.v X := by
    apply (h j).induct (P:=fun v => ∀ w : N M, lo w ≠ 0 → first w = j →
      dropW w = v → M.mem w.v X)
    · unfold Internal
      apply D.allN
      let w := Num.norm (V.last (base M))
      exact (w.lo.eq (Num.const 0)).neg.imp (((firstD w).eq (Num.const j)).imp
        (((dropD w).eq (Num.norm (V.root M)).up).imp (w.v.mem (V.const X))))
    intro v ih w hw t b
    apply step w
    intro i a
    rw [e.2 w hw,t,b] at a
    exact ih i a _ (by rw [len_child]; exact sn _) ((first_child _ _ hw).trans t)
      ((drop_child _ _ hw).trans (congrArg (fun s => child s i) b))
  intro w
  apply step
  intro i _
  exact below (first (child w i)) _ (child w i) (by rw [len_child]; exact sn _) rfl rfl

theorem leaf_exists (k : N M) :
    ∃ r, Well r ∧ ∀ w, tag r w = leafTag k := by
  obtain ⟨r,e⟩ := make_tag _ (inside_const (leafTag k))
  refine ⟨r,?_,e⟩
  intro X step w
  apply step
  intro i a
  rw [e,active,leafTag,lo_cp] at a
  rcases a with z|⟨z,_⟩
  · exact (sn _ z).elim
  have b := congrArg pred z
  change pred (S (S (0 : N M))) = pred (S 0) at b
  rw [pred_s,pred_s] at b
  exact (sn _ b).elim

end IU8111DC
