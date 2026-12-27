import IUActualSharpValidation

/-! The sharp set is the complete finite elementary diagram on a fixed block of
parameters and a set of representatives of all finite increasing tuple lengths.
Its truth test quantifies over a single bounded level. -/

noncomputable section
namespace IU.CardinalFoundation.Silver

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms Mark Presentation Inside CutTemplate
open scoped Ordinal Cardinal
universe u
variable {κ : Cardinal.{u}} {I : Type} {m n : ℕ}

def Allowed (Z D R g : ZFSet.{u}) : Prop :=
  ∀ i y : Z, ZFSet.pair i.val y.val ∈ g → y.val ∈ D ∨ y.val ∈ R

def Entry (Z P D R E z : ZFSet.{u}) : Prop :=
  ∃ t : Fin 4 → ↥Z, (t 0).val ∈ om ∧ Tree Z (t 0).val (t 1).val ∧
    VectorOf Z (t 0).val E (t 2).val ∧ Allowed Z D R (t 2).val ∧
    Free Z (t 2).val (t 3).val ∧ z = key (t 0).val (numeral 0) (t 1).val (t 3).val ∧
    ValidAt Z E P z tags

def Diagram (Z P D R E s : ZFSet.{u}) : Prop :=
  ∀ z : Z, z.val ∈ s ↔ Entry Z P D R E z.val

theorem diagram_def (hk : κ.IsInaccessible) (P D R E s : I) :
    DefP (fun v : Values κ I => Diagram (V κ) (v P).val (v D).val (v R).val (v E).val
      (v s).val) := by
  let J := (I ⊕ Fin 1) ⊕ Fin 4
  have z := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  have t (i : Fin 4) := DefF.var (κ := κ) (I := J) (.inr i)
  have v (i : I) := DefF.var (κ := κ) (I := J) (.inl (.inl i))
  have i := DefF.var (κ := κ) (I := J ⊕ Fin 1) (.inr 0)
  have y := DefF.var (κ := κ) (I := (J ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have args := (((i.lift.pair y hk).mem (t 2).lift.lift).imp
    ((y.mem (v D).lift.lift).or (y.mem (v R).lift.lift))).all.all
  have actual := z.reindex (Sum.inl : I ⊕ Fin 1 → J)
  have eq := actual.eq ((t 0).key (DefF.numeral_const hk 0) (t 1) (t 3) hk)
  have ok := (free_def hk (t 2) (t 3)).and (eq.and (DefP.sat hk (v E) (v P) actual))
  have complete := (vector_def hk (t 0) (v E) (t 2)).and (args.and ok)
  have entry := (((t 0).mem (omega_def hk)).and ((tree_def hk (t 0) (t 1)).and complete)).exs
  exact ((z.mem (DefF.var (.inl s))).iff entry).all

def Fits (D R : ZFSet.{u}) {E : ZFSet.{u}} (v : Fin n → ↥E) : Prop :=
  ∀ j, (v j).val ∈ D ∨ (v j).val ∈ R

def Code {E : ZFSet.{u}} (φ : language.Formula (Fin n)) (v : Fin n → ↥E) :=
  row φ v (default : Fin 0 → ↥E)

def DiagramSet (P D R E : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ (n : ℕ) (φ : language.Formula (Fin n)) (v : Fin n → ↥E),
    z = Code φ v ∧ Fits D R v ∧ @Formula.Realize language _ (structureOn P E) _ φ v)
    (rowsBound E)

theorem diagram_mem (hk : κ.IsInaccessible) (P D R : ZFSet.{u}) (E : Cell κ) :
    DiagramSet P D R E.val ∈ V κ :=
  ZFSet.mem_vonNeumann_of_subset ZFSet.sep_subset (rowsBound_mem hk E.prop)

theorem diagram_read (P D R E : ZFSet.{u}) (φ : language.Formula (Fin n)) (v : Fin n → ↥E)
    (hv : Fits D R v) :
    Code φ v ∈ DiagramSet P D R E ↔ @Formula.Realize language _ (structureOn P E) _ φ v := by
  constructor
  · intro h
    apply (row_true φ v default P).mp
    obtain ⟨_,k,ψ,w,e,_,r⟩ := ZFSet.mem_sep.mp h
    change Code φ v ∈ TrueRows P E
    rw [e]
    exact (row_true ψ w default P).mpr r
  · exact fun h => ZFSet.mem_sep.mpr ⟨row_bound φ v default,n,φ,v,rfl,hv,h⟩

theorem allowed_iff (hk : κ.IsInaccessible) (D R E : Cell κ) (v : Fin n → ↥E.val) :
    Allowed (V κ) D.val R.val (tuple v) ↔ Fits D.val R.val v := by
  constructor
  · exact fun h i => h ⟨_,nat_mem hk i.val⟩
      ⟨_,(ZFSet.isTransitive_vonNeumann _).mem_trans (v i).prop E.prop⟩
      ((mem_argumentGraph i _).mpr rfl)
  · intro h i y hy
    obtain ⟨k,_,e⟩ := pair_mem_graph.mp hy
    rw [← e]
    exact h k.down

theorem entry_iff (hk : κ.IsInaccessible) (P D R E z : Cell κ) :
    Entry (V κ) P.val D.val R.val E.val z.val ↔
    z.val ∈ DiagramSet P.val D.val R.val E.val := by
  constructor
  · rintro ⟨t,h0,h1,h2,h3,h4,h5,h6⟩
    obtain ⟨l,e⟩ := Internal.mem_ω.mp h0
    rw [e] at h1 h2 h5
    obtain ⟨φ,hφ⟩ := (tree_iff hk (t 1)).mp h1
    obtain ⟨v,hv⟩ := (tuple_iff hk E (t 2)).mp h2
    rw [hv] at h3 h4
    have ez : z.val = Code φ v := by
      rw [h5,← hφ,(free_iff hk E v (t 3)).mp h4]
      rfl
    rw [ez] at h6 ⊢
    exact (diagram_read _ _ _ _ φ v ((allowed_iff hk D R E v).mp h3)).mpr
      ((validAt_iff hk E.prop P.val φ v default).mp h6)
  · intro hz
    obtain ⟨_,l,φ,v,ez,h,r⟩ := ZFSet.mem_sep.mp hz
    rw [ez]
    exact ⟨![⟨_,nat_mem hk l⟩,⟨_,syntax_in_V hk φ⟩,⟨_,tuple_mem hk E v⟩,
      ⟨_,env_small hk E.prop v⟩],numeral_mem_omega l,(tree_iff hk _).mpr ⟨φ,rfl⟩,
      (tuple_iff hk E _).mpr ⟨v,rfl⟩,(allowed_iff hk D R E v).mpr h,
      (free_iff hk E v _).mpr rfl,rfl,(validAt_iff hk E.prop P.val φ v default).mpr r⟩

theorem diagram_iff (hk : κ.IsInaccessible) (P D R E s : Cell κ) :
    Diagram (V κ) P.val D.val R.val E.val s.val ↔
    s.val = DiagramSet P.val D.val R.val E.val :=
  ⟨fun h => ext_in s.prop (diagram_mem hk _ _ _ E) fun z =>
    (h z).trans (entry_iff hk P D R E z),
    fun e z => by rw [e]; exact (entry_iff hk P D R E z).symm⟩

def Reps (hk : κ.IsInaccessible) (p : Data κ) (c b R : Cell κ) : Prop :=
  c.val ∈ R.val ∧ ∀ i : Cell κ, i.val ∈ R.val →
    Point hk p i.val ∧ i.val ∉ c.val ∧ i.val ∈ b.val ∧
      ∃ j : Cell κ, j.val ∈ R.val ∧ i.val ∈ j.val

theorem reps_def (hk : κ.IsInaccessible) (ρ : Fixed → I) (c b R : I) :
    DefP (fun v : Values κ I => Reps hk (v ∘ ρ) (v c) (v b) (v R)) := by
  have i := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  have j := DefF.var (κ := κ) (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have larger := ((j.mem (DefF.var (.inl (.inl R)))).and (i.lift.mem j)).ex
  have lt := (i.mem (DefF.var (.inl c))).not.and ((i.mem (DefF.var (.inl b))).and larger)
  have q := ((i.mem (DefF.var (.inl R))).imp ((point_def hk (Sum.inl ∘ ρ) (.inr 0)).and lt)).all
  exact ((DefF.var c).mem (DefF.var R)).and q

def Representatives (C : ZFSet.{u} → Prop) (c b : Ordinal.{u}) (R : ZFSet.{u}) : Prop :=
  C c.toZFSet ∧ C b.toZFSet ∧ c.toZFSet ∈ R ∧
  ∀ i ∈ R, C i ∧ i ∉ c.toZFSet ∧ i ∈ b.toZFSet ∧ ∃ j ∈ R, i ∈ j

theorem reps_iff (hk : κ.IsInaccessible) (p : Data κ) (R : Cell κ)
    {c b : Ordinal.{u}} (hc : c < κ.ord) (hb : b < κ.ord) :
    Point hk p c.toZFSet ∧ Point hk p b.toZFSet ∧
    Reps hk p ⟨_,ord_mem hc⟩ ⟨_,ord_mem hb⟩ R ↔
      Representatives (Points hk p) c b R.val := by
  have tr := ZFSet.isTransitive_vonNeumann κ.ord
  constructor
  · rintro ⟨h,k,e,g⟩
    refine ⟨⟨ord_mem hc,h⟩,⟨ord_mem hb,k⟩,e,?_⟩
    intro i hi
    have m := tr.mem_trans hi R.prop
    obtain ⟨l,a,t,j,r,s⟩ := g ⟨_,m⟩ hi
    exact ⟨⟨m,l⟩,a,t,j.val,r,s⟩
  · rintro ⟨h,k,e,g⟩
    refine ⟨h.2,k.2,e,?_⟩
    intro i hi
    obtain ⟨l,a,t,j,r,s⟩ := g _ hi
    exact ⟨l.2,a,t,⟨_,tr.mem_trans r R.prop⟩,r,s⟩

theorem representatives_exist (hk : κ.IsInaccessible)
    {C : ZFSet.{u} → Prop} {P : ZFSet.{u}} (cl : GoodClass κ C P)
    {c : Ordinal.{u}} (hc : C c.toZFSet) :
    ∃ (b : Ordinal.{u}) (R : Cell κ), Representatives C c b R.val := by
  let J := {i : Ordinal.{u} // C i.toZFSet}
  have succ (j : J) : ∃ k : J, j < k := by
    obtain ⟨b,_,lt,h⟩ := cl.2.1 j.val (class_lt cl.1 j.prop)
    exact ⟨⟨b,h⟩,lt⟩
  choose f hf using succ
  let t (n : ℕ) := Nat.rec (motive := fun _ => J) ⟨c,hc⟩ (fun _ j => f j) n
  have mono : StrictMono t := strictMono_nat_of_lt_succ (fun n => hf (t n))
  let r := fun n : ULift.{u} ℕ => (t n.down).val.toZFSet
  have size : #(ULift.{u} ℕ) < κ := by simpa using hk.aleph0_lt
  let R : Cell κ := ⟨_,range_mem hk size r (fun i => (cl.1 _ (t i.down).prop).1)⟩
  obtain ⟨b,_,lt,hb⟩ := cl.2.1 _ (ZFSet.mem_vonNeumann.mp R.prop)
  refine ⟨b,R,hc,hb,ZFSet.mem_range.mpr ⟨⟨0⟩,rfl⟩,?_⟩
  intro i hi
  have hx := (ZFSet.rank_lt_of_mem hi).trans lt
  obtain ⟨⟨n⟩,rfl⟩ := ZFSet.mem_range.mp hi
  change (t n).val.toZFSet.rank < b at hx
  rw [Ordinal.rank_toZFSet] at hx
  exact ⟨(t n).prop,fun z => (not_lt_of_ge (mono.monotone (Nat.zero_le n)))
    (Ordinal.toZFSet_mem_toZFSet_iff.mp z),
    Ordinal.toZFSet_mem_toZFSet_iff.mpr hx,_,ZFSet.mem_range.mpr ⟨⟨n+1⟩,rfl⟩,
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (hf (t n))⟩

theorem reps_sequence {C : ZFSet.{u} → Prop} {P R : ZFSet.{u}} {c b : Ordinal.{u}}
    (cl : GoodClass κ C P) (h : Representatives C c b R) :
    ∃ f : ℕ → Ordinal.{u}, f 0 = c ∧ StrictMono f ∧
      ∀ i, (f i).toZFSet ∈ R ∧ C (f i).toZFSet ∧ f i < b := by
  choose g hg using fun j : R => show ∃ k : R, j.val ∈ k.val from by
    obtain ⟨k,hk,lt⟩ := (h.2.2.2 _ j.prop).2.2.2
    exact ⟨⟨_,hk⟩,lt⟩
  let t (i : ℕ) := Nat.rec (motive := fun _ => ↥R) ⟨_,h.2.2.1⟩ (fun _ j => g j) i
  refine ⟨fun i => (t i).val.rank,Ordinal.rank_toZFSet _,
    strictMono_nat_of_lt_succ (fun i => ZFSet.rank_lt_of_mem (hg (t i))),?_⟩
  intro i
  obtain ⟨e,_,lt,_⟩ := h.2.2.2 _ (t i).prop
  dsimp only
  rw [← Ordinal.toZFSet_mem_toZFSet_iff,(cl.1 _ e).2.toZFSet_rank_eq]
  exact ⟨(t i).prop,e,lt⟩

/-- Read any finite query on an arbitrary order-matched tuple in the entire
relative universe. The left side only involves one bounded set of codes. -/
theorem diagram_transfer {C : ZFSet.{u} → Prop} {P R : ZFSet.{u}} {c b : Ordinal.{u}}
    (cl : GoodClass κ C P) (reps : Representatives C c b R)
    (φ : language.Formula (Fin n)) (v : Fin n → ↥(levels P b))
    (w : Fin n → ↥(levels P κ.ord)) (hv : Fits (levels P c) R v)
    (h : Align C (levels P c) (Subtype.val ∘ v) (Subtype.val ∘ w)) :
    Code φ v ∈ DiagramSet P (levels P c) R (levels P b) ↔
    @Formula.Realize language _ (structureOn P (levels P κ.ord)) _ φ w := by
  have el := (cl.2.2 b reps.2.1).1
  have e := (cl.2.2 c reps.1).2 φ (inclusion el.choose ∘ v) w
  have eq : Subtype.val ∘ (inclusion el.choose ∘ v) = Subtype.val ∘ v :=
    funext fun _ => rfl
  rw [eq] at e
  exact (diagram_read _ _ _ _ φ v hv).trans ((el.choose_spec φ v).symm.trans (e h))

theorem diagram_neg (P D R E : ZFSet.{u}) (φ : language.Formula (Fin n)) (v : Fin n → ↥E)
    (hv : Fits D R v) :
    Code φ.not v ∈ DiagramSet P D R E ↔ Code φ v ∉ DiagramSet P D R E := by
  let := structureOn P E
  rw [diagram_read _ _ _ _ _ _ hv,diagram_read _ _ _ _ _ _ hv,Formula.realize_not]

theorem diagram_complete {C : ZFSet.{u} → Prop} {P R : ZFSet.{u}} {c b : Ordinal.{u}}
    (cl : GoodClass κ C P) (reps : Representatives C c b R)
    (f : Fin m → Ordinal.{u}) (inc : StrictMono f)
    (above : ∀ j, c ≤ f j) (pts : ∀ j, C (f j).toZFSet)
    (w : Fin n → ↥(levels P κ.ord))
    (slots : ∀ j, (w j).val ∈ levels P c ∨ ∃ i, (w j).val = (f i).toZFSet) :
    ∃ v : Fin n → ↥(levels P b), Fits (levels P c) R v ∧
      Align C (levels P c) (Subtype.val ∘ v) (Subtype.val ∘ w) ∧
      ∀ φ : language.Formula (Fin n),
        (Code φ v ∈ DiagramSet P (levels P c) R (levels P b) ↔
         @Formula.Realize language _ (structureOn P (levels P κ.ord)) _ φ w) := by
  obtain ⟨r,h0,mono,hr⟩ := reps_sequence cl reps
  have cb : c < b := h0 ▸ (hr 0).2.2
  have slot (j) : ∃ z : levels P b, (z.val ∈ levels P c ∧ (w j).val = z.val) ∨
      ∃ i : Fin m, z.val = (r i.val).toZFSet ∧ (w j).val = (f i).toZFSet := by
    rcases slots j with h|⟨i,h⟩
    · exact ⟨⟨_,observed.monotone _ cb.le h⟩,.inl ⟨h,rfl⟩⟩
    exact ⟨⟨_,(observed.toZFSet_mem_iff P).mpr (hr i.val).2.2⟩,.inr ⟨i,rfl,h⟩⟩
  choose v hv using slot
  have fits : Fits (levels P c) R v := by
    intro j
    rcases hv j with h|⟨i,e,_⟩
    · exact .inl h.1
    exact .inr (e.symm ▸ (hr i.val).1)
  have al : Align C (levels P c) (Subtype.val ∘ v) (Subtype.val ∘ w) := by
    constructor
    · intro j
      rcases hv j with h|⟨i,e,g⟩
      · exact .inl h
      right
      simp only [Function.comp_apply,e,g,observed.toZFSet_mem_iff]
      exact ⟨not_lt_of_ge (h0 ▸ mono.monotone (Nat.zero_le i.val)),not_lt_of_ge (above i),
        (hr i.val).2.1,pts i⟩
    · intro i j hi hj
      obtain ⟨k,e,g⟩ := (hv i).resolve_left (fun z => hi z.1)
      obtain ⟨l,p,q⟩ := (hv j).resolve_left (fun z => hj z.1)
      simp only [Function.comp_apply,e,g,p,q,Ordinal.toZFSet_mem_toZFSet_iff,
        mono.lt_iff_lt,inc.lt_iff_lt]
      rfl
  exact ⟨v,fits,al,fun φ => diagram_transfer cl reps φ v w fits al⟩

end IU.CardinalFoundation.Silver
