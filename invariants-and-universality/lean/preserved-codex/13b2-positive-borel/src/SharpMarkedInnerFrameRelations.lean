import SharpMarkedInnerAtoms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop}

def sharpBAssignmentPush (U O e g f x : Nat) : SharpBoundedFormula :=
  (sharpBAtPair f e x).and (.allMem O (.allMem (O+1) (.allMem (U+2)
    (.imp (sharpBSucc 1 2) (.imp (sharpBAtPair (g+3) 2 0) (sharpBAtPair (f+3) 1 0))))))

theorem sharp_bassignment_push_sat (s : Nat → V.obj) (U O e g f x : Nat)
    (o : s O = V.omega) (ee : s e = V.empty) (mg : V.Map (s g) V.omega (s U)) :
    (sharpBAssignmentPush U O e g f x).sat V s ↔ sharpAssignmentPush V (s g) (s f) (s x) := by
  unfold sharpBAssignmentPush sharpAssignmentPush
  rw [SharpBoundedFormula.sat_and,sharp_bat_pair_sat,ee]
  refine and_congr_right fun _ => ?_
  change (∀ n, V.mem n (s O) → ∀ m, V.mem m (s O) → ∀ y, V.mem y (s U) →
    (sharpBSucc 1 2).sat V (push y (push m (push n s))) →
    (sharpBAtPair (g+3) 2 0).sat V (push y (push m (push n s))) →
    (sharpBAtPair (f+3) 1 0).sat V (push y (push m (push n s)))) ↔ _
  simp only [sharp_bsucc_sat,sharp_bat_pair_sat]
  change (∀ n, V.mem n (s O) → ∀ m, V.mem m (s O) → ∀ y, V.mem y (s U) →
    m = V.succ n → V.atPair (s g) n y → V.atPair (s f) m y) ↔ _
  rw [o]
  exact ⟨fun h n m y no e t => h n no m (e.symm ▸ V.laws.infinity.1.2 _ no) y (pair_domain mg t).2 e t,
    fun h n no m _ y _ e t => h n m y no e t⟩

def sharpBBodyRel : SharpBoundedFormula :=
  .someMem 5 (.someMem 6 (.someMem 8 (.someMem 9 (.someMem 12
    ((sharpBOrdered 6 4 2).and ((sharpBOrdered 5 3 1).and
      ((sharpBAtPair 12 4 3).and (sharpBAssignmentPush 13 14 15 2 1 0))))))))

theorem sharp_inner_body_rel (Z : SharpActualInnerZF V I)
    {D C E F U : V.obj} (dc : I D) (cc : I C) (ec : I E) (fc : I F) (uc : I U)
    (nodes : V.Product C E D) (env : ∀ a, V.mem a E → V.Map a V.omega U) :
    ∃ H, I H ∧ V.Rel D D H (fun p q => ∃ c d a b x, p = V.ordered c a ∧ q = V.ordered d b ∧
      V.atPair F c d ∧ V.mem x U ∧ sharpAssignmentPush V a b x) := by
  let tail := push C (push E (push F (push U (push V.omega (V.env V.empty)))))
  have tc (n : Nat) : I (tail n) := by
    rcases n with _|_|_|_|_|n
    · exact cc
    · exact ec
    · exact fc
    · exact uc
    · exact Z.ordinals _ V.omega_ord
    · exact Z.zero
  obtain ⟨H,hc,hr⟩ := sharp_inner_relation Z dc dc tail tc sharpBBodyRel
  refine ⟨H,hc,hr.1,fun p q pd qd => (hr.2 p q pd qd).trans ?_⟩
  let s := push q (push p (push (V.ordered p q) (push D (push D tail))))
  have test (c d a b x : V.obj) (ae : V.mem a E) :
      ((sharpBOrdered 6 4 2).and ((sharpBOrdered 5 3 1).and
        ((sharpBAtPair 12 4 3).and (sharpBAssignmentPush 13 14 15 2 1 0)))).sat V
        (push x (push b (push a (push d (push c s))))) ↔
      p = V.ordered c a ∧ q = V.ordered d b ∧ V.atPair F c d ∧ sharpAssignmentPush V a b x := by
    simp only [SharpBoundedFormula.sat_and,sharp_bordered_sat,sharp_bat_pair_sat]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      sharp_bassignment_push_sat _ _ _ _ _ _ _ rfl rfl (env a ae)
  unfold sharpBBodyRel
  simp only [SharpBoundedFormula.sat_someMem]
  constructor
  · rintro ⟨c,_,d,_,a,ae,b,_,x,xu,h⟩
    obtain ⟨pq,qq,ed,ag⟩ := (test c d a b x ae).mp h
    exact ⟨c,d,a,b,x,pq,qq,ed,xu,ag⟩
  · rintro ⟨c,d,a,b,x,pq,qq,ed,xu,ag⟩
    obtain ⟨i,j,ic,je,eq⟩ := (nodes p).mp pd
    obtain ⟨i',j',i'C,j'E,eq'⟩ := (nodes q).mp qd
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (pq.symm.trans eq)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (qq.symm.trans eq')
    exact ⟨c,ic,d,i'C,a,je,b,j'E,x,xu,(test c d a b x je).mpr ⟨pq,qq,ed,ag⟩⟩

def sharpBBinaryRel : SharpBoundedFormula :=
  .someMem 5 (.someMem 6 (.someMem 8
    ((sharpBOrdered 4 2 0).and ((sharpBOrdered 3 1 0).and (sharpBAtPair 10 2 1)))))

theorem sharp_inner_binary_rel (Z : SharpActualInnerZF V I)
    {D C E F : V.obj} (dc : I D) (cc : I C) (ec : I E) (fc : I F)
    (nodes : V.Product C E D) :
    ∃ L, I L ∧ V.Rel D D L (fun p q => ∃ c d a, p = V.ordered c a ∧ q = V.ordered d a ∧ V.atPair F c d) := by
  let s := push C (push E (V.env F))
  have sc (n : Nat) : I (s n) := by rcases n with _|_|n; exact cc; exact ec; exact fc
  obtain ⟨L,lc,h⟩ := sharp_inner_relation Z dc dc s sc sharpBBinaryRel
  refine ⟨L,lc,h.1,fun p q pd qd => (h.2 p q pd qd).trans ?_⟩
  unfold sharpBBinaryRel
  simp only [SharpBoundedFormula.sat_someMem,SharpBoundedFormula.sat_and,sharp_bordered_sat,sharp_bat_pair_sat]
  constructor
  · rintro ⟨c,_,d,_,a,_,pf,qf,f⟩
    exact ⟨c,d,a,pf,qf,f⟩
  · rintro ⟨c,d,a,pf,qf,f⟩
    obtain ⟨c',a',c'C,a'E,v⟩ := (nodes p).mp pd
    obtain ⟨d',b',d'C,_,w⟩ := (nodes q).mp qd
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (pf.symm.trans v)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (qf.symm.trans w)
    exact ⟨c,c'C,d,d'C,a,a'E,pf,qf,f⟩

def sharpBQuantifierMask : SharpBoundedFormula :=
  sharpBPairAt 1 2 (.someMem 3 (sharpBAtPair 6 2 0))

theorem sharp_inner_quantifier_mask (Z : SharpActualInnerZF V I)
    {D C E F : V.obj} (dc : I D) (cc : I C) (ec : I E) (fc : I F)
    (nodes : V.Product C E D) (range : ∀ c b, V.atPair F c b → V.mem b C) :
    ∃ Q, I Q ∧ ∀ p, V.mem p Q ↔ V.mem p D ∧ (∃ c g b, p = V.ordered c g ∧ V.atPair F c b) := by
  let s := push C (push E (V.env F))
  have sc (n : Nat) : I (s n) := by rcases n with _|_|n; exact cc; exact ec; exact fc
  let test := sharpBPairAt 1 2 (.someMem 3 (sharpBAtPair 6 2 0))
  obtain ⟨Q,qc,h⟩ := sharp_inner_bounded_separation Z dc test s sc
  refine ⟨Q,qc,fun p => (h p).trans (and_congr_right fun pd => ?_)⟩
  change (sharpBPairAt 1 2 (.someMem 3 (sharpBAtPair 6 2 0))).sat V (push p s) ↔ _
  rw [sharp_bpair_at_sat]
  constructor
  · rintro ⟨c,g,_,_,e,t⟩
    obtain ⟨b,_,q⟩ := (SharpBoundedFormula.sat_someMem _ _ _).mp t
    exact ⟨c,g,b,e,(sharp_bat_pair_sat _ _ _ _).mp q⟩
  · rintro ⟨c,g,b,e,t⟩
    obtain ⟨c',g',cC,gE,ee⟩ := (nodes p).mp pd
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (e.symm.trans ee)
    exact ⟨c,g,cC,gE,e,(SharpBoundedFormula.sat_someMem _ _ _).mpr
      ⟨b,range c b t,(sharp_bat_pair_sat _ _ _ _).mpr t⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
