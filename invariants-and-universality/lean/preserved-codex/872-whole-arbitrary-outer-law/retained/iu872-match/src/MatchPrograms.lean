import Statement872
import DyadicAE
import JoinCone

/-!
Internal program numbers for the archived recursion clauses. Both the
program relation and the inversion and uniqueness arguments use separation
inside the set structure. No recursion over external program syntax occurs.
-/

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {n f f' t g a r s C y : V}

set_option maxHeartbeats 6000000

/-- Four disjoint labels, the first four internal naturals. -/
private def Tag (M : Ops V) (t : V) (p q r s : Prop) :=
  (t = M.zero ∧ p) ∨ (t = M.succ M.zero ∧ q) ∨
  (t = M.succ (M.succ M.zero) ∧ r) ∨ (t = M.succ (M.succ (M.succ M.zero)) ∧ s)

include h in
private theorem tag_cases {p q u v p' q' u' v' : Prop}
    (e : Tag M t p q u v) (d : Tag M t p' q' u' v') :
    (p ∧ p') ∨ (q ∧ q') ∨ (u ∧ u') ∨ (v ∧ v') := by
  have ne {i} : ¬ M.zero = M.succ i := Ne.symm h.succ_ne_zero
  have eq {i j} : M.succ i = M.succ j ↔ i = j := ⟨h.succ_cancel,congrArg M.succ⟩
  rcases e with ⟨rfl,a⟩|⟨rfl,a⟩|⟨rfl,a⟩|⟨rfl,a⟩ <;>
    simp only [Tag,eq,ne,h.succ_ne_zero,false_and,true_and,false_or,or_false] at d
  · exact .inl ⟨a,d⟩
  · exact .inr (.inl ⟨a,d⟩)
  · exact .inr (.inr (.inl ⟨a,d⟩))
  · exact .inr (.inr (.inr ⟨a,d⟩))

include h in
private theorem tag_exists {p q u v : Prop} (e : p ∨ q ∨ u ∨ v) :
    ∃ t, M.E t M.N ∧ Tag M t p q u v := by
  rcases e with a|a|a|a
  · exact ⟨_,h.ind.1,.inl ⟨rfl,a⟩⟩
  · exact ⟨_,h.ind.2 _ h.ind.1,.inr (.inl ⟨rfl,a⟩)⟩
  · exact ⟨_,h.ind.2 _ (h.ind.2 _ h.ind.1),.inr (.inr (.inl ⟨rfl,a⟩))⟩
  · exact ⟨_,h.ind.2 _ (h.ind.2 _ (h.ind.2 _ h.ind.1)),.inr (.inr (.inr ⟨rfl,a⟩))⟩

private def InitialAt (t f : V) := Tag M t
  (∀ i j, M.E i M.N → (M.App f i j ↔ j = M.zero))
  (∀ i j, M.E i M.N → (M.App f i j ↔ j = M.succ i))
  (∀ i j, M.E i M.N → (M.App f i j ↔ ∃ k, M.Enc h.pairTable j k i))
  (∀ i j, M.E i M.N → (M.App f i j ↔ ∃ k, M.Enc h.pairTable k j i))

private def BinaryAt (t g a f : V) := Tag M t
  (∀ i v, M.App f i v ↔ ∃ j k, M.App g i j ∧ M.App a i k ∧ M.Enc h.pairTable j k v)
  (∀ i v, M.App f i v ↔ ∃ j, M.App a i j ∧ M.App g j v)
  (∀ i v, M.App f i v ↔ ∃ b n, M.Enc h.pairTable b n i ∧ M.PrimTrace h.pairTable g a b n v)
  (¬ M.zero = M.zero)

include h in
private theorem partial_eq (p : M.Partial f) (q : M.Partial f')
    (e : ∀ i j, M.E i M.N → (M.App f i j ↔ M.App f' i j)) : f = f' := by
  apply h.ext
  intro z
  constructor
  · intro hz
    obtain ⟨i,j,hi,_,rfl⟩ := p.1 _ hz
    exact (e i j hi).mp hz
  · intro hz
    obtain ⟨i,j,hi,_,rfl⟩ := q.1 _ hz
    exact (e i j hi).mpr hz

private theorem initial_eq (p : M.Partial f) (q : M.Partial f')
    (u : h.InitialAt t f) (v : h.InitialAt t f') : f = f' := by
  apply h.partial_eq p q
  intro i j hi
  rcases h.tag_cases u v with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
    exact (a _ _ hi).trans (b _ _ hi).symm

private theorem binary_eq (p : M.Partial f) (q : M.Partial f')
    (u : h.BinaryAt t g a f) (v : h.BinaryAt t g a f') : f = f' := by
  apply h.partial_eq p q
  intro i j _
  rcases h.tag_cases u v with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨bad,_⟩
  · exact (a i j).trans (b i j).symm
  · exact (a i j).trans (b i j).symm
  · exact (a i j).trans (b i j).symm
  · exact (bad rfl).elim

/-- Factor out the binary operation table so the definition of the least
relation uses only applications to this already separated set. -/
private theorem binary_table (C : V) :
    ∃ B, ∀ t g a f, M.App B (M.op t (M.op g a)) f ↔
      M.E t M.N ∧ M.E g C ∧ M.E a C ∧ M.E f C ∧ h.BinaryAt t g a f := by
  let p := fun x f => ∃ t g a, x = M.op t (M.op g a) ∧ h.BinaryAt t g a f
  obtain ⟨B,_,b⟩ := h.graph (h.prod M.N (h.prod C C)) C p
    (by unfold p BinaryAt Tag PrimTrace Enc; zf_form)
  refine ⟨B,?_⟩
  intro t g a f
  rw [b,h.op_mem,h.op_mem]
  constructor
  · rintro ⟨⟨ht,hg,ha⟩,hf,t',g',a',e,d⟩
    obtain ⟨rfl,eg⟩ := h.op_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp eg
    exact ⟨ht,hg,ha,hf,d⟩
  · rintro ⟨ht,hg,ha,hf,d⟩
    exact ⟨⟨ht,hg,ha⟩,hf,t,g,a,rfl,d⟩

variable {B : V}

/-- The outer label chooses oracle, initial, binary, or search. The payload
of a binary instruction stores the specific rule and two argument indices. -/
private def Instruction (y B r n f : V) :=
  ∃ t u, M.Enc h.pairTable t u n ∧ Tag M t
    (f = y)
    (h.InitialAt u f)
    (∃ b k i j g a, M.Enc h.pairTable b k u ∧ M.Enc h.pairTable i j k ∧
      M.App r i g ∧ M.App r j a ∧ M.App B (M.op b (M.op g a)) f)
    (∃ g, M.App r u g ∧ M.SearchRule h.pairTable g f)

private def ProgramClosed (y B C r : V) :=
  ∀ n f, M.E n M.N → M.E f C → h.Instruction y B r n f → M.App r n f

private theorem instruction_mono (sub : ∀ i g, M.App r i g → M.App s i g)
    (e : h.Instruction y B r n f) : h.Instruction y B s n f := by
  obtain ⟨t,u,enc,d⟩ := e
  refine ⟨t,u,enc,?_⟩
  rcases d with a|a|⟨v,b,k,i,j,g,a,eb,ek,ig,ja,op⟩|⟨v,g,ug,op⟩
  · exact .inl a
  · exact .inr (.inl a)
  · exact .inr (.inr (.inl ⟨v,b,k,i,j,g,a,eb,ek,sub _ _ ig,sub _ _ ja,op⟩))
  · exact .inr (.inr (.inr ⟨v,g,sub _ _ ug,op⟩))

/-- The intersection of all closed program relations is closed.
The one-step image of that intersection is itself closed, giving inversion. -/
private theorem least_programs (y B C : V) :
    ∃ r, h.ProgramClosed y B C r ∧
      (∀ s, h.ProgramClosed y B C s → ∀ i g, M.App r i g → M.App s i g) ∧
      ∀ n f, M.App r n f → M.E n M.N ∧ M.E f C ∧ h.Instruction y B r n f := by
  let p := fun n f => ∀ s, h.ProgramClosed y B C s → M.App s n f
  obtain ⟨r,_,er⟩ := h.graph M.N C p
    (by unfold p ProgramClosed Instruction InitialAt Tag SearchRule Enc; zf_form)
  have least (s) (cs : h.ProgramClosed y B C s) (i g) (e : M.App r i g) :
      M.App s i g := ((er i g).mp e).2.2 s cs
  have closed : h.ProgramClosed y B C r := by
    intro n f hn hf e
    exact (er _ _).mpr ⟨hn,hf,fun s cs => cs _ _ hn hf (h.instruction_mono (least s cs) e)⟩
  obtain ⟨s,_,es⟩ := h.graph M.N C (h.Instruction y B r)
    (by unfold Instruction InitialAt Tag SearchRule Enc; zf_form)
  have back (i g) (v : M.App s i g) : M.App r i g := by
    obtain ⟨hi,hg,d⟩ := (es _ _).mp v
    exact closed _ _ hi hg d
  have cs : h.ProgramClosed y B C s :=
    fun _ _ hn hf e => (es _ _).mpr ⟨hn,hf,h.instruction_mono back e⟩
  exact ⟨r,closed,least,fun n f a => (es n f).mp (least s cs n f a)⟩

private theorem instruction_eq
    (table : ∀ t g a f, M.App B (M.op t (M.op g a)) f ↔
      M.E t M.N ∧ M.E g C ∧ M.E a C ∧ M.E f C ∧ h.BinaryAt t g a f)
    (unique : ∀ i g a, M.App s i g → M.App r i a → g = a)
    (p : M.Partial f) (q : M.Partial f')
    (d : h.Instruction y B s n f) (d' : h.Instruction y B r n f') : f = f' := by
  obtain ⟨t,u,en,v⟩ := d
  obtain ⟨t',u',en',v'⟩ := d'
  obtain ⟨rfl,rfl⟩ := h.enc_inj en en'
  rcases h.tag_cases v v' with ⟨e,e'⟩|⟨e,e'⟩|⟨e,e'⟩|⟨e,e'⟩
  · exact e.trans e'.symm
  · exact h.initial_eq p q e e'
  · obtain ⟨b,k,i,j,g,a,eb,ek,ig,ja,op⟩ := e
    obtain ⟨b',k',i',j',g',a',eb',ek',ig',ja',op'⟩ := e'
    obtain ⟨rfl,rfl⟩ := h.enc_inj eb eb'
    obtain ⟨rfl,rfl⟩ := h.enc_inj ek ek'
    obtain rfl := unique _ _ _ ig ig'
    obtain rfl := unique _ _ _ ja ja'
    exact h.binary_eq p q ((table _ _ _ _).mp op).2.2.2.2 ((table _ _ _ _).mp op').2.2.2.2
  · obtain ⟨g,ug,b⟩ := e
    obtain ⟨g',ug',b'⟩ := e'
    obtain rfl := unique _ _ _ ug ug'
    exact h.partial_eq p q (fun i j _ => (b i j).trans (b' i j).symm)

/-- Restricting the relation to results unique at their code leaves a
closed relation, so by leastness no results are lost. -/
private theorem program_unique
    (typed : ∀ f, M.E f C → M.Partial f)
    (table : ∀ t g a f, M.App B (M.op t (M.op g a)) f ↔
      M.E t M.N ∧ M.E g C ∧ M.E a C ∧ M.E f C ∧ h.BinaryAt t g a f)
    (closed : h.ProgramClosed y B C r)
    (least : ∀ s, h.ProgramClosed y B C s → ∀ i g, M.App r i g → M.App s i g)
    (inv : ∀ n f, M.App r n f → M.E n M.N ∧ M.E f C ∧ h.Instruction y B r n f) :
    ∀ n f f', M.App r n f → M.App r n f' → f = f' := by
  let q := fun n f => M.App r n f ∧ ∀ g, M.App r n g → f = g
  obtain ⟨s,_,es⟩ := h.graph M.N C q (by unfold q; zf_form)
  have sub (n f) (v : M.App s n f) : M.App r n f := ((es _ _).mp v).2.2.1
  have det (n f g) (v : M.App s n f) : M.App r n g → f = g := ((es _ _).mp v).2.2.2 g
  have cs : h.ProgramClosed y B C s := by
    intro n f hn hf e
    refine (es _ _).mpr ⟨hn,hf,closed _ _ hn hf (h.instruction_mono sub e),?_⟩
    intro g z
    obtain ⟨_,hg,d⟩ := inv _ _ z
    exact h.instruction_eq table det (typed _ hf) (typed _ hg) e d
  exact fun n f g nf => det n f g (least s cs n f nf)

/-- The range is defined by separation. The archived recursion rules
give new codes from old ones by the same internal number pairing. -/
private theorem program_range
    (yc : M.E y C) (cc : M.ClosedRec h.pairTable C)
    (table : ∀ t g a f, M.App B (M.op t (M.op g a)) f ↔
      M.E t M.N ∧ M.E g C ∧ M.E a C ∧ M.E f C ∧ h.BinaryAt t g a f)
    (closed : h.ProgramClosed y B C r)
    (inv : ∀ n f, M.App r n f → M.E n M.N ∧ M.E f C ∧ h.Instruction y B r n f) :
    ∃ D, M.E y D ∧ M.ClosedRec h.pairTable D ∧ ∀ f, M.E f D → ∃ n, M.App r n f := by
  obtain ⟨D,e⟩ := h.sep C (fun f => ∃ n, M.App r n f) (by zf_form)
  have sub (g) (hg : M.E g D) : M.E g C := ((e _).mp hg).1
  have code (g) (hg : M.E g D) : ∃ n, M.E n M.N ∧ M.App r n g := by
    obtain ⟨n,ng⟩ := ((e _).mp hg).2
    exact ⟨n,(inv _ _ ng).1,ng⟩
  have put {n f} (hn : M.E n M.N) (hf : M.E f C) (i : h.Instruction y B r n f) :
      M.E f D := (e f).mpr ⟨hf,n,closed _ _ hn hf i⟩
  have z := h.ind.1
  have one := h.ind.2 _ z
  have two := h.ind.2 _ one
  have three := h.ind.2 _ two
  refine ⟨D,?_,?_,fun f hf => ((e _).mp hf).2⟩
  · obtain ⟨n,hn,en,_⟩ := h.pair_table_total z z
    exact put hn yc ⟨_,_,en,.inl ⟨rfl,rfl⟩⟩
  intro f pf gen
  rcases gen with init|⟨g,a,hg,ha,bin⟩|⟨g,hg,srch⟩
  · have hf := cc _ pf (.inl init)
    have choice : ∃ b, M.E b M.N ∧ h.InitialAt b f := by
      unfold InitialAt
      apply h.tag_exists
      exact init
    obtain ⟨b,hb,rul⟩ := choice
    obtain ⟨n,hn,en,_⟩ := h.pair_table_total one hb
    exact put hn hf ⟨_,_,en,.inr (.inl ⟨rfl,rul⟩)⟩
  · have hf := cc _ pf (.inr (.inl ⟨g,a,sub _ hg,sub _ ha,bin⟩))
    obtain ⟨i,hi,ig⟩ := code g hg
    obtain ⟨j,hj,ja⟩ := code a ha
    have choice : ∃ b, M.E b M.N ∧ h.BinaryAt b g a f := by
      unfold BinaryAt
      apply h.tag_exists
      exact bin.imp_right (fun v => v.imp_right Or.inl)
    obtain ⟨b,hb,rul⟩ := choice
    obtain ⟨k,hk,ek,_⟩ := h.pair_table_total hi hj
    obtain ⟨u,hu,eu,_⟩ := h.pair_table_total hb hk
    obtain ⟨n,hn,en,_⟩ := h.pair_table_total two hu
    have op := (table _ _ _ _).mpr ⟨hb,sub _ hg,sub _ ha,hf,rul⟩
    exact put hn hf ⟨_,_,en,.inr (.inr (.inl ⟨rfl,b,k,i,j,g,a,eu,ek,ig,ja,op⟩))⟩
  · have hf := cc _ pf (.inr (.inr ⟨g,sub _ hg,srch⟩))
    obtain ⟨u,hu,ug⟩ := code g hg
    obtain ⟨n,hn,en,_⟩ := h.pair_table_total three hu
    exact put hn hf ⟨_,_,en,.inr (.inr (.inr ⟨rfl,g,ug,srch⟩))⟩

/-- A single internal, possibly partial, enumeration of exactly the
partial graphs recursive in y. No standardness of the code is required. -/
theorem match_programs {y : V} (hy : M.E y h.tape) :
    ∃ r, (∀ n x, M.App r n x → M.E n M.N ∧ M.Partial x ∧ h.TuringLe x y) ∧
      (∀ n x x', M.App r n x → M.App r n x' → x = x') ∧
      ∀ x, M.Partial x → h.TuringLe x y → ∃ n, M.App r n x := by
  obtain ⟨C,yc,cc,spec,minimal⟩ := h.recursive_class hy
  obtain ⟨B,table⟩ := h.binary_table C
  obtain ⟨r,closed,least,inv⟩ := h.least_programs y B C
  have det := h.program_unique (fun f e => ((spec f).mp e).1) table closed least inv
  obtain ⟨D,yd,cd,code⟩ := h.program_range yc cc table closed inv
  refine ⟨r,?_,det,?_⟩
  · intro n x e
    obtain ⟨hn,hx,_⟩ := inv _ _ e
    exact ⟨hn,(spec x).mp hx⟩
  · intro x p t
    exact code _ (minimal _ cd yd _ ((spec _).mpr ⟨p,t⟩))

end IU872.ZF.Ops.Model
