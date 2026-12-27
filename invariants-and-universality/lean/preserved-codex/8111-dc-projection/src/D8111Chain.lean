import D8111Feasible

/-! An internally growing chain of strings has an internal limit,
including chains of nonstandard length inside omega. -/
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

variable {u v w : N M} {f g : Fn M}
def Extends (u v : N M) := Pre u v ∧ lo u < lo v
def Split (u v w : N M) :=
  Extends u v ∧ Extends u w ∧ ¬ Pre v w ∧ ¬ Pre w v
theorem extendsD (d : Num A i) (e : Num A j) :
    D A (fun z => Extends (i z) (j z)) := (D.pre d e).and (d.lo.lt e.lo)
theorem splitD (d : Num A i) (e : Num A j) (f : Num A k) :
    D A (fun z => Split (i z) (j z) (k z)) :=
  (extendsD d e).and ((extendsD d f).and ((D.pre e f).neg.and (D.pre f e).neg))

theorem not_split (s : Split u v w) (b : Begins v f) (c : Begins w f) : False :=
  (total (lo v) (lo w)).elim (fun e => s.2.2.1 (pre_of_begins b c e))
    (fun e => s.2.2.2 (pre_of_begins c b (le_of_lt e)))

theorem pre_tab (h : Inside f) (d : u ≤ v) : Pre (tab u f) (tab v f) :=
  pre_of_begins (own_tab h _) (own_tab h _) (by rwa [lo_tab,lo_tab])
theorem prefix_in (h : Inside f) : Inside (fun i => tab i f) :=
  graph_exists ((Num.norm (V.root M)).tab (FnV.fixed h))

theorem growing_limit (d : Inside g) (e : ∀ i, Extends (g i) (g (S i))) :
    ∃ f, Inside f ∧ (∀ i, Begins (g i) f) ∧ ∀ i, i ≤ lo (g i) := by
  have size : ∀ i, i ≤ lo (g i) := by
    apply D.ind (r:=fun i => i ≤ lo (g i))
    · let n := Num.norm (V.root M)
      exact n.le ((FnV.fixed d).call n).lo
    · exact zle _
    exact fun i h => Sle.mpr (llt h (e i).2)
  have m (i j) (a : i ≤ j) : Pre (g i) (g j) := by
    apply D.ind (r:=fun k => i ≤ k → Pre (g i) (g k)) _ _ _ j a
    · let n := Num.norm (V.root M)
      exact ((Num.const i).le n).imp (D.pre (Num.const _) ((FnV.fixed d).call n))
    · intro l
      rw [anti l (zle _)]
      exact Pre.refl _
    intro k ih t
    rcases t with rfl|t
    · exact Pre.refl _
    exact (ih (ltS.mp t)).trans (e _).1
  let f := fun i => look (g (S i)) i
  let n := Num.norm (V.root M)
  have h : Inside f := graph_exists (((FnV.fixed d).call n.s).look n)
  refine ⟨f,h,?_,size⟩
  intro j i a
  rcases total j (S i) with t|t
  · exact (m j _ t).2 i a
  exact ((m _ _ (le_of_lt t)).2 i (Sle.mp (size _))).symm

theorem chain_branch {p : Plays M} {r : Real M} (d : Inside g)
    (e : ∀ i, Extends (g i) (g (S i))) (t : ∀ i, Feasible r (addr p) (g i)) :
    ∃ f, Inside f ∧ Branch r (addr p) f ∧ ∀ i, Begins (g i) f := by
  obtain ⟨f,u,b,s⟩ := growing_limit d e
  exact ⟨f,u,fun i => feasible_down (t i)
    (pre_of_begins (own_tab u i) (b i) (by rw [lo_tab]; exact s i)),b⟩

theorem iter_in {a : N M} {T : N M → N M → N M} (d : Step T) :
    Inside (iter a T) :=
  graph_exists (Num.iter (s:=fun _ => T) (Num.const a) (Num.norm (V.root M))
    (d (Num.norm (V.last _)).up (Num.norm (V.last _))))

theorem disjoint_jump {p : Plays M} {r : Real M} (d : Thin r) (t : ∀ i, Feasible r (addr p) (g i))
    (h : Inside g) (s : ∀ i, ∃ j k, Split (g i) (g j) (g k)) : False := by
  obtain ⟨J,inj⟩ := d p
  let keep := fun i (n : N M × N M) => Extends (g n.1) (g n.2) ∧
    ¬∃ z : M.obj, Branch r (addr p) (val M z) ∧ Begins (g n.2) (val M z) ∧ Index J (val M z) = i
  have kd (i j) : LocalPred M (fun k => keep i (j,k)) := by
    intro Γ A k v
    let w := (FnV.fixed h).call v
    apply D.and
    · exact extendsD (Num.const (g j)) w
    apply D.neg; apply D.ex
    let f := FnV.rd (V.last A)
    exact (branchD (RV.const _) (V.const _) f).and ((beginsD w.up f).and
      ((indexD (V.const _) f).eq (Num.const _)))
  have exists_next (i j) : ∃ k, keep i (j,k) := by
    obtain ⟨l,m,z⟩ := s j
    by_cases a : ∃ v : M.obj, Branch r (addr p) (val M v) ∧ Begins (g l) (val M v) ∧
        Index J (val M v) = i
    · obtain ⟨v,dv,bv,iv⟩ := a
      refine ⟨m,z.2.1,?_⟩
      rintro ⟨u,du,bu,iu⟩
      rw [inj _ _ (fnVal M u) (fnVal M v) du dv (iu.trans iv.symm)] at bu
      exact not_split z bv bu
    exact ⟨l,z.1,a⟩
  let T := fun i j => minim (fun k => keep i (j,k))
  have td : Step T := by
    intro Γ A i j u v
    apply minD
    unfold Family
    let n := (FnV.fixed h).call (Num.norm (V.last A))
    apply D.and (extendsD ((FnV.fixed h).call v.up) n)
    apply D.neg; apply D.ex
    let f := FnV.rd (V.last A.up)
    exact (branchD (RV.const _) (V.const _) f).and ((beginsD n.up f).and
      ((indexD (V.const _) f).eq u.up.up))
  let a := iter 0 T
  have c : Inside a := iter_in td
  have k (i) : keep i (a i,a (S i)) := by
    unfold a; rw [iter_succ _ td]
    exact (min_spec (kd i _) (exists_next i _)).1
  have b : Inside (fun i => g (a i)) := graph_exists
    ((FnV.fixed h).call ((FnV.fixed c).call (Num.norm (V.root _))))
  obtain ⟨f,u,e,v⟩ := chain_branch (p:=p) (r:=r) b (fun i => (k i).1) (fun _ => t _)
  exact (k (Index J f)).2 ⟨graphOf f,by rw [u.graph.fun_eq]; exact ⟨e,v _,rfl⟩⟩

end IU8111DC
