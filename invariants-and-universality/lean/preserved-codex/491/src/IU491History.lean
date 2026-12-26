import IU491Opens

/-! Unique histories for open approximations on the actual address relation. -/
namespace InvariantsUniversality.JPCube.Effective
open Set JP491EffectiveSeparation Computable

variable {ι α : Type} [Primcodable ι] [Primcodable α]

abbrev Table (ι : Type) := Addr → ι → Space

def table (ι : Type) [Primcodable ι] (r : RealVar) : Table ι :=
  fun a i => gen fun u => r (Encodable.encode ((a,i),u))

def recordTable (T : Table ι) : RealVar :=
  pack (fun z : (Addr × ι) × W => cyl z.2 ⊆ T z.1.1 z.1.2)

theorem read_record {T : Table ι} (h : ∀ a i, IsOpen (T a i)) :
    table ι (recordTable T) = T := by
  funext a i
  simp only [table, recordTable, pack_apply]
  exact gen_covers (h a i)

theorem tableOpen (ι : Type) [Primcodable ι] :
    AO (fun r (z : Addr × ι) => table ι r z.1 z.2) := by
  unfold table
  apply AO.generated
  exact Ar.read Computable.encode

theorem lookupOpen {a : α → Addr} {i : α → ι} (ha : Computable a) (hi : Computable i) :
    AO (fun r x => table ι r (a x) (i x)) := (tableOpen ι).sub (ha.pair hi)

def Local (c : Code) (G : Table ι → Table ι) : Prop :=
  ∀ a T U, (∀ b, Child c b a → T b = U b) → G T a = G U a

def Valid (G : Table ι → Table ι) (r : RealVar) : Prop :=
  r = recordTable (G (table ι r))

theorem valid_ar {G : Table ι → Table ι}
    (hG : AO (fun r (z : Addr × ι) => G (table ι r) z.1 z.2)) :
    Ar (fun r (_ : Unit) => Valid G r) := by
  refine Ar.equiv (p := fun r (_ : Unit) => ∀ n : ℕ, r n ↔
    ∃ z : (Addr × ι) × W, Encodable.encode z = n ∧ cyl z.2 ⊆ G (table ι r) z.1.1 z.1.2) ?_
    (fun _ _ => by simp only [Valid, recordTable, pack, funext_iff, eq_iff_iff])
  · apply Ar.all
    refine (Ar.read snd).iff ?_
    apply Ar.ex
    exact (Ar.eq (Computable.encode.comp snd) (snd.comp fst)).conj (hG.cov.sub snd)

theorem valid_fixed {G : Table ι → Table ι}
    (hG : AO (fun r (z : Addr × ι) => G (table ι r) z.1 z.2))
    {r : RealVar} (hr : Valid G r) : table ι r = G (table ι r) :=
  (congrArg (table ι) hr).trans (read_record fun a i => hG.op r (a,i))

theorem history {c : Code} (h : WellFounded (Child c)) {G : Table ι → Table ι}
    (loc : Local c G)
    (hG : AO (fun r (z : Addr × ι) => G (table ι r) z.1 z.2)) : ∃! r, Valid G r := by
  classical
  let cut (a : Addr) (prev : (b : Addr) → Child c b a → ι → Space) : Table ι :=
    fun b => if e : Child c b a then prev b e else fun _ => ∅
  let T := h.fix (C := fun _ => ι → Space) fun a prev => G (cut a prev) a
  let U (a : Addr) := cut a (fun b _ => T b)
  have recT (a) : T a = G (U a) a := WellFounded.fix_eq _ _ _
  have act (a b) (e : Child c b a) : U a b = T b := dite_eq_left e
  have fixT : T = G T := funext fun a => (recT a).trans (loc a (U a) T (act a))
  have op (a : Addr) : ∀ i, IsOpen (T a i) := by
    induction a using h.induction with
    | h a ih =>
      have uo : ∀ b i, IsOpen (U a b i) := by
        intro b i
        by_cases e : Child c b a
        · rw [act a b e]
          exact ih b e i
        · simp [U, cut, e]
      intro i
      rw [recT a, ← read_record uo]
      exact hG.op _ (a,i)
  have good : Valid G (recordTable T) := by
    unfold Valid
    rw [read_record op, ← fixT]
  refine ⟨recordTable T, good, ?_⟩
  intro r hr
  have eq : table ι r = T := by
    funext a
    induction a using h.induction with
    | h a ih =>
      exact (congrFun (valid_fixed hG hr) a).trans
        ((loc _ _ _ ih).trans (congrFun fixT a).symm)
  exact hr.trans (congrArg recordTable ((congrArg G eq).trans fixT.symm))

def payload (l : Label) : W := (l.getD none).getD []

theorem pay_comp : Computable payload :=
  (Computable.id.option_getD (const none)).option_getD (const [])

theorem inner_history {c : Code} (h : WellFounded (Child c)) {G : Table ι → Table ι}
    (loc : Local c G) (hG : AO (fun r (z : Addr × ι) => G (table ι r) z.1 z.2))
    (out : RealVar → ℕ → Option Bool) (ho : Fn out) :
    ∃ r, table ι r = G (table ι r) ∧ Hyperarithmetic (out r) := by
  obtain ⟨r, hr, hu⟩ := history h loc hG
  exact ⟨r, valid_fixed hG hr, hyper_of_history _ _ (valid_ar hG) ⟨r, hr⟩ out ho
    fun s hs => congrArg out (hu s hs)⟩

end InvariantsUniversality.JPCube.Effective
