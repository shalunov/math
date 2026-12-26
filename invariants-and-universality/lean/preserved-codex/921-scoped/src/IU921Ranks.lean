import IU921Obstructions
namespace InvariantsUniversality.TypicalConstantSelection

abbrev State := ℕ × Duo × List Duo
def width (a : State) := a.2.1.1.length
def row (a : State) (i : ℕ) : Duo := (a.2.2).getD i ([],[])
def root (m : ℕ) : State := (m,([],[]),[])
def Next (T N : Tree) (u v : Word) (b a : State) : Prop :=
  b.1 = a.1 ∧ Grows a.2.1 b.2.1 ∧
  ∀ i < width b, Accept N b.1 b.2.1 i ∧ Grows (row a i) (row b i) ∧
    Valid T u v (query b.1 b.2.1 i) (row b i)

variable {T N : Tree} {u v : Word}

theorem next_wf (h : Safe N (Realized T u v)) : WellFounded (Next T N u v) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨f,hf⟩
  let m := (f 0).1
  have he (n : ℕ) : (f n).1 = m := by
    induction n with
    | zero => rfl
    | succ n ih => exact (hf n).1.trans ih
  obtain ⟨x,w,hp⟩ := trace_limit (fun n => (f (n+1)).2.1)
    (fun n => (hf (n+1)).2.1) (hf 0).2.1.2.2.2
  apply h m x w
  intro i
  have step (n : ℕ) (hi : i < n) :
      Accept N m (trace2 x w (i+1)) i ∧ Grows (row (f n) i) (row (f (n+1)) i) ∧
      Valid T u v (query m (trace2 x w (i+1)) i) (row (f (n+1)) i) := by
    have hl := hi.trans_le (hp n).1
    have hh := (hf n).2.2 i hl
    have ep : (f (n+1)).2.1 = trace2 x w (width (f (n+1))) := (hp n).2
    have loc := local_test N m x w hl
    rw [he,ep] at hh
    exact ⟨loc.2.mp hh.1,hh.2.1,loc.1 ▸ hh.2.2⟩
  refine ⟨(step (i+1) (by omega)).1,?_⟩
  let p := fun j => row (f (i+1+j+1)) i
  exact valid_limit p (fun j => (step (i+1+j+1) (by omega)).2.1)
    (fun j => (step (i+1+j) (by omega)).2.2) (step (i+1) (by omega)).2.1.2.2.2

abbrev RankIndex := State × Word × Duo

def Rules (T N : Tree) (u v : Word) (X : RankIndex → Prop) : Prop :=
  ∀ a s p, X (a,s,p) ↔ ∃ q, Grows p q ∧ Valid T u v s q ∧
    ∀ b, Next T N u v b a → X (b,s,q)

def Allowed (X : RankIndex → Prop) (s : Word) : Prop :=
  ∀ m, X (root m,s,([],[]))

theorem rules_exist (h : WellFounded (Next T N u v)) : ∃ X, Rules T N u v X := by
  let F := fun (a : State) (g : ∀ b, Next T N u v b a → Word → Duo → Prop)
    (s : Word) (p : Duo) => ∃ q, Grows p q ∧ Valid T u v s q ∧
      ∀ b, ∀ h : Next T N u v b a, g b h s q
  let X := h.fix (C := fun _ => Word → Duo → Prop) F
  refine ⟨fun i => X i.1 i.2.1 i.2.2,?_⟩
  intro a s p
  change X a s p ↔ ∃ q, Grows p q ∧ Valid T u v s q ∧ ∀ b, Next T N u v b a → X b s q
  exact iff_of_eq (congrFun (congrFun (h.fix_eq F a) s) p)

theorem rules_unique (h : WellFounded (Next T N u v)) {X Y : RankIndex → Prop}
    (hx : Rules T N u v X) (hy : Rules T N u v Y) : X = Y := by
  have e (a : State) : ∀ s p, X (a,s,p) ↔ Y (a,s,p) := by
    induction a using h.induction with
    | h a ih =>
      intro s p
      rw [hx,hy]
      exact exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ =>
        forall_congr' fun b => forall_congr' fun hb => ih b hb s q
  funext ⟨a,s,p⟩
  exact propext (e a s p)

variable {X : RankIndex → Prop}

theorem keep_realized (h : WellFounded (Next T N u v)) (hx : Rules T N u v X)
    {s : Word} (hs : Realized T u v s) : Allowed X s := by
  obtain ⟨x,w,hb,hu,hv,he⟩ := hs
  have aux (a : State) : ∀ n, X (a,s,trace2 x w n) := by
    induction a using h.induction with
    | h a ih =>
      intro n
      apply (hx _ _ _).mpr
      refine ⟨trace2 x w (n+1),trace_grows x w (Nat.lt_succ_self _),?_,fun b h' => ih b h' _⟩
      unfold Valid
      simp only [trace2,plen]
      refine ⟨fun h => (ptake x h).trans hu,fun h => (ptake w h).trans hv,
        fun h => (ptake x h).trans he,fun i hi => ?_⟩
      change T (cut (trace2 x w (n+1)) i)
      rw [cut_trace x w (Nat.le_of_lt_succ hi)]
      exact hb i
  exact fun m => aux (root m) 0

theorem safe_allowed (h : WellFounded (Next T N u v)) (hx : Rules T N u v X) :
    Safe N (Allowed X) := by
  intro m x w bad
  let s (i : ℕ) := query m (trace2 x w (i+1)) i
  let I (a : State) := a.1 = m ∧ a.2.1 = trace2 x w (width a) ∧
    (∀ t, Allowed X t → X (a,t,([],[]))) ∧ ∀ i, X (a,s i,row a i)
  have base : I (root m) := ⟨rfl,rfl,fun _ ht => ht _,fun i => (bad i).2 m⟩
  have step (a : State) (ha : I a) : ∃ b, I b ∧ Next T N u v b a := by
    choose q hq using fun i => (hx _ _ _).mp (ha.2.2.2 i)
    let n := width a + 1
    let b : State := (m,trace2 x w n,pref q n)
    have wb : width b = n := plen _ _
    have eq (i : ℕ) (hi : i < n) : row b i = q i := pref_getD q _ hi
    have e : Next T N u v b a := by
      refine ⟨ha.1.symm,?_,?_⟩
      · rw [ha.2.1]
        exact trace_grows x w (Nat.lt_succ_self _)
      · intro i hi
        rw [wb] at hi
        rw [eq i hi]
        have loc := local_test N m x w hi
        change Accept N m (trace2 x w n) i ∧ _ ∧ Valid T u v (query m (trace2 x w n) i) _
        rw [loc.1]
        exact ⟨loc.2.mpr (bad i).1,(hq i).1,(hq i).2.1⟩
    have inherit (t : Word) (ht : Allowed X t) : X (b,t,([],[])) := by
      obtain ⟨p,_,_,hp⟩ := (hx _ _ _).mp (ha.2.2.1 t ht)
      obtain ⟨z,hz,hv,hz'⟩ := (hx _ _ _).mp (hp b e)
      exact (hx _ _ _).mpr ⟨z,⟨List.nil_prefix,List.nil_prefix,
        Nat.zero_lt_of_lt hz.2.2.1,hz.2.2.2⟩,hv,hz'⟩
    refine ⟨b,⟨rfl,by rw [wb],inherit,fun i => ?_⟩,e⟩
    by_cases hi : i < n
    · rw [eq i hi]
      exact (hq i).2.2 b e
    · have emp : row b i = ([],[]) := by
        change (pref q n).getD i ([],[]) = _
        rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hi)]
      rw [emp]
      exact inherit (s i) (bad i).2
  obtain ⟨f,_,_,hf⟩ := follow (R := fun a b => Next T N u v b a) (P := I) base step
  exact (wellFounded_iff_isEmpty_descending_chain.mp h).false ⟨f,hf⟩

end InvariantsUniversality.TypicalConstantSelection
