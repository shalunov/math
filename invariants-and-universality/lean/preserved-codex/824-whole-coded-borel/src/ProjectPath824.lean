import D8111Connectives

/-! A single integer sequence contains two coordinates and the Boolean
certificate for a coded relation. A finite test only consults the
corresponding finite prefix of the parameter. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option maxRecDepth 5100
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.Project
universe u
variable {M : Model.{u}}
open Classical
variable {Γ : Type u} {A : Ctx M Γ}
variable {i : Γ → N M} {a b : Γ → Real M} {t : Γ → Fn M}
variable {r x y : Real M} {w v : N M} {f g : Fn M}

def nodes (r x : Real M) (w : N M) :=
  Viable r w ∧ ∀ i, i < lo w → lo (lo (look w i)) = bit x i

def path (r x : Real M) (f : Fn M) :=
  ∀ n, nodes r x (tab n f)

def alive (r x : Real M) (w : N M) :=
  ∃ f, Inside f ∧ path r x f ∧ Begins w f

theorem nodesD (d : RV A a) (e : RV A b) (n : Num A i) :
    D A (fun z => nodes (a z) (b z) (i z)) := by
  apply D.and (viableD d n)
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.lt n.lo.up).imp ((n.up.look j).lo.lo.eq (bitD e.up j))

theorem pathD (d : RV A a) (e : RV A b) (v' : FnV A t) :
    D A (fun z => path (a z) (b z) (t z)) := by
  apply D.allN
  exact nodesD d.up e.up ((Num.norm (V.last A)).tab v'.up)

theorem alive_iff : alive r x w ↔
    ∃ z : M.obj, path r x (val M z) ∧ Begins w (val M z) := by
  constructor
  · rintro ⟨f,u,h,c⟩
    exact ⟨graphOf f,by rw [u.graph.fun_eq]; exact ⟨h,c⟩⟩
  exact fun ⟨z,h,c⟩ => ⟨_,fnVal M z,h,c⟩

theorem aliveD (d : RV A a) (e : RV A b) (n : Num A i) :
    D A (fun z => alive (a z) (b z) (i z)) := by
  have k : D A (fun s => ∃ z : M.obj, path (a s) (b s) (val M z) ∧ Begins (i s) (val M z)) := by
    apply D.ex
    let u := FnV.rd (V.last A)
    exact (pathD d.up e.up u).and (beginsD n.up u)
  exact k.congr (fun _ => alive_iff.symm)

theorem nodes_agree (e : Agree x y (lo w)) : nodes r x w ↔ nodes r y w := by
  refine and_congr Iff.rfl (forall_congr' fun i => imp_congr_right fun l => ?_)
  rw [e i l]

theorem nodes_down (d : nodes r x w) (c : Pre v w) : nodes r x v := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h
    have y := d.1.1 (tll h c.1)
    rw [pos,rightSeq,c.2 _ h]
    exact y
  · intro j i a
    exact (local_same (lookup_in v) (lookup_in w)
      (fun k p => c.2 k (tll p a))).mpr (d.1.2 j i (ll a c.1))
  · intro i h
    rw [c.2 i h]
    exact d.2 _ (tll h c.1)

theorem path_iff (u : Inside f) :
    path r x f ↔ Accepts r f ∧ (∀ i, lo (lo (f i)) = bit x i) := by
  constructor
  · intro h
    refine ⟨accepts_of_limit u (fun n =>
      ⟨tab n f,by rw [lo_tab]; exact refl _,own_tab u n,(h n).1⟩),?_⟩
    intro i
    have e := (h (S i)).2 i (by rw [lo_tab]; exact next _)
    rw [look_tab u (next _)] at e
    exact e
  rintro ⟨h,p⟩ n
  refine ⟨viable_of_accepts u h (own_tab u n),?_⟩
  intro i a
  rw [own_tab u _ i a,p]

theorem limit (u : Inside f)
    (d : ∀ n : N M, ∃ w : N M, n ≤ lo w ∧ Begins w f ∧ nodes r x w) :
    path r x f := by
  intro n
  obtain ⟨w,l,c,a⟩ := d n
  exact nodes_down a (pre_of_begins (own_tab u n) c (by rwa [lo_tab]))

theorem growing_path (d : Inside g) (e : ∀ i, Extends (g i) (g (S i)))
    (a : ∀ i, nodes r x (g i)) :
    ∃ f, Inside f ∧ path r x f ∧ ∀ i, Begins (g i) f := by
  obtain ⟨f,u,b,l⟩ := growing_limit d e
  exact ⟨f,u,limit u (fun n => ⟨g n,l n,b n,a n⟩),b⟩

theorem alive_node (d : alive r x w) : nodes r x w := by
  obtain ⟨f,u,t,b⟩ := d
  exact nodes_down (t (lo w)) (pre_of_begins b (own_tab u (lo w)) (by rw [lo_tab]; exact refl _))

theorem alive_child : alive r x w ↔ ∃ i, alive r x (child w i) := by
  constructor
  · rintro ⟨f,u,t,b⟩
    refine ⟨f (lo w),f,u,t,?_⟩
    intro j l
    rw [len_child] at l
    rcases ltS.mp l with e|e
    · subst j
      exact at_child _ _
    rw [before_child _ _ e]
    exact b j e
  rintro ⟨i,f,u,t,b⟩
  refine ⟨f,u,t,b.pre ⟨?_,?_⟩⟩
  · rw [len_child]; exact le_of_lt (next _)
  · exact fun _ l => (before_child _ _ l).symm

theorem alive_nil : alive r x (nilW M) ↔ ∃ f, Inside f ∧ path r x f := by
  constructor
  · exact fun ⟨f,u,p,_⟩ => ⟨f,u,p⟩
  rintro ⟨f,u,p⟩
  have b := own_tab u 0
  rw [empty_tab u] at b
  exact ⟨f,u,p,b⟩

end IU8111DC.Project
