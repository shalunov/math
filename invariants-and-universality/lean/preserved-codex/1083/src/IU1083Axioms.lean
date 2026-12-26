import IU1083Sentences

/-! A finite list of closed sentences for the fixed axioms. Infinity is
ordinary inductive-set existence. One separation instance extracts ω.
Choice is stated as ordinal enumeration, in the orientation used by Covers. -/
noncomputable section
namespace IU1083.FO.Sentences
open IU1082 IUActualGroundForcing IUActualGroundForcing.Membership ZFSet
variable {M x y : Z}

def zero (x : Tm) := A fun t => negation (member t x)
def successor (x y : Tm) := A fun t => equiv (member t y) (either (equal t x) (member t x))
def transitive (x : Tm) := Ab x fun t => Ab t fun u => member u x
def ordinal (x : Tm) := both (transitive x) (Ab x transitive)
def discrete (x : Tm) := either (zero x) (Eb x fun y => successor y x)
def finiteOrd (x : Tm) := both (ordinal x) (both (discrete x) (Ab x discrete))

def infinity : Formula := (E fun a => both (Eb a zero)
  (Ab a fun x => Eb a fun y => successor x y)) 0

def natSep : Formula := (A fun a => separate a finiteOrd) 0

def entry (x y f : Tm) := Eb f fun p => ordered x y p

def enumeration : Formula := (A fun a => E fun b => both (ordinal b) (E fun f =>
  both (Ab a fun x => Eb b fun y => entry x y f)
    (Ab a fun x => Ab a fun z => Ab b fun y =>
      implies (entry x y f) (implies (entry z y f) (equal x z))))) 0

def axioms : List Formula :=
  [infinity,natSep,Clause.pairing.code,Clause.unions.code,Clause.power.code,enumeration]

def theory (L : List Instance) := axioms ++ L.map sentence
def Satisfies (M : Z) (L : List Formula) := ∀ a ∈ L, a.Realize M []
def Closed (L : List Formula) := ∀ a ∈ L, a.Scoped 0 ∧ a.Pure

theorem axioms_closed : Closed axioms := by
  intro a h
  simp only [axioms,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem closed (L : List Instance) : Closed (theory L) := by
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · exact axioms_closed a h
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
  exact sentence_ok _

/-- The empty order is used only to apply the public language agreement lemma.
No filter or interpretation of names is invoked. -/
def emptyOrder (t : M.IsTransitive) (h : (∅ : Z) ∈ M) : InternalForcing M where
  down := fun hy hx => t.mem_trans hx hy
  carrier := ∅
  orderCode := ∅
  carrier_mem := h
  order_mem := h
  order_sub := fun {_} hx => (notMem_empty _ hx).elim
  refl := fun p => (notMem_empty _ p.property).elim
  trans := fun hx => (notMem_empty _ hx).elim

theorem has_empty (t : M.IsTransitive) (h : x ∈ M) : (∅ : Z) ∈ M := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    by_cases k : ∃ y, y ∈ x
    · obtain ⟨y,hy⟩ := k
      exact ih y hy (t.mem_trans hy h)
    have he : x = ∅ := ZFSet.ext fun y => iff_of_false (fun hy => k ⟨y,hy⟩) (notMem_empty _)
    exact he ▸ h

def Empty (M x : Z) := ∀ t ∈ M, t ∉ x
def Succ (M x y : Z) := ∀ t ∈ M, t ∈ y ↔ t = x ∨ t ∈ x
def Disc (M x : Z) := Empty M x ∨ ∃ y ∈ x, Succ M y x
def Trans (x : Z) := ∀ y ∈ x, ∀ z ∈ y, z ∈ x
def Ord (x : Z) := Trans x ∧ ∀ y ∈ x, Trans y
def NatOrd (M x : Z) := Ord x ∧ Disc M x ∧ ∀ y ∈ x, Disc M y

theorem empty_iff (t : M.IsTransitive) (h : x ∈ M) : Empty M x ↔ x = ∅ := by
  refine ⟨fun he => ZFSet.ext fun y => iff_of_false (fun hy => he y (t.mem_trans hy h) hy)
    (notMem_empty _),?_⟩
  rintro rfl y _
  exact notMem_empty y

theorem succ_iff (t : M.IsTransitive) (hx : x ∈ M) (hy : y ∈ M) :
    Succ M x y ↔ y = insert x x := by
  constructor
  · intro k
    apply ZFSet.ext
    intro z
    rw [mem_insert_iff]
    by_cases hz : z ∈ M
    · exact k _ hz
    refine iff_of_false (fun h => hz (t.mem_trans h hy)) ?_
    rintro (rfl|h)
    · exact hz hx
    · exact hz (t.mem_trans h hx)
  · rintro rfl _ _
    exact mem_insert_iff

theorem ord_iff : Ord x ↔ x.IsOrdinal := by
  have h (z : Z) : Trans z ↔ z.IsTransitive :=
    ⟨fun e _ ha {_} hb => e _ ha _ hb,fun e _ ha _ hb => e _ ha hb⟩
  simp only [Ord,h,isOrdinal_iff_forall_mem_isTransitive]

theorem succ_eq (n : ℕ) : nat (n+1) = insert (nat n) (nat n) := by
  rw [nat,Nat.cast_succ,Ordinal.toZFSet_add_one]
  rfl

theorem disc_nat (n : ℕ) : Disc M (nat n) := by
  cases n with
  | zero => exact Or.inl (by simp [Empty,nat])
  | succ n =>
    rw [succ_eq]
    exact Or.inr ⟨_,mem_insert _ _,fun _ _ => mem_insert_iff⟩

theorem nat_iff (t : M.IsTransitive) (hx : x ∈ M) : NatOrd M x ↔ x ∈ ZFSet.omega := by
  constructor
  · induction x using ZFSet.inductionOn with
    | _ x ih =>
      rintro ⟨o,d,k⟩
      rcases d with d|⟨y,hy,h⟩
      · rw [(empty_iff t hx).mp d]
        exact omega_zero
      have hm := t.mem_trans hy hx
      have ho := ord_iff.mp o
      have w := ih y hy hm ⟨ord_iff.mpr (ho.mem hy),k y hy,fun z hz =>
        k z (ho.mem_trans hz hy)⟩
      rw [(succ_iff t hm hx).mp h]
      exact omega_succ w
  · intro h
    rw [omega_eq_nat_range] at h
    obtain ⟨n,rfl⟩ := mem_range.mp h
    refine ⟨ord_iff.mpr (isOrdinal_toZFSet _),disc_nat n,?_⟩
    intro y hy
    induction n generalizing y with
    | zero => simp [nat] at hy
    | succ n ih =>
      rw [succ_eq,mem_insert_iff] at hy
      rcases hy with rfl|h'
      · exact disc_nat n
      · exact ih (t.mem_trans (by rw [succ_eq]; exact mem_insert _ _) hx) (mem_range_self n) _ h'

theorem omega_mem (t : M.IsTransitive)
    (hi : infinity.eval M []) (hs : natSep.eval M []) : ZFSet.omega ∈ M := by
  change ∃ a ∈ M, (∃ x ∈ a, Empty M x) ∧ ∀ x ∈ a, ∃ y ∈ a, Succ M x y at hi
  change ∀ a ∈ M, ∃ b ∈ M, ∀ z ∈ M, z ∈ b ↔ z ∈ a ∧ NatOrd M z at hs
  obtain ⟨a,ha,⟨x,hx,e⟩,f⟩ := hi
  have sub (n : ℕ) : nat n ∈ a := by
    induction n with
    | zero => simpa [nat,(empty_iff t (t.mem_trans hx ha)).mp e] using hx
    | succ n ih =>
      obtain ⟨y,hy,k⟩ := f _ ih
      rwa [succ_eq,← (succ_iff t (t.mem_trans ih ha) (t.mem_trans hy ha)).mp k]
  obtain ⟨b,hb,k⟩ := hs _ ha
  have eq : b = ZFSet.omega := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hm := t.mem_trans hz hb
      exact (nat_iff t hm).mp ((k z hm).mp hz).2
    · intro hz
      have hza : z ∈ a := by
        rw [omega_eq_nat_range] at hz
        obtain ⟨n,rfl⟩ := mem_range.mp hz
        exact sub n
      have hm := t.mem_trans hza ha
      exact (k z hm).mpr ⟨hza,(nat_iff t hm).mpr hz⟩
  exact eq ▸ hb

theorem basic_of_axioms (t : M.IsTransitive) (h : Satisfies M axioms) : Basic M := by
  have ne := h infinity (by simp [axioms])
  unfold infinity E at ne
  rw [Formula.Realize] at ne
  obtain ⟨x,hx,_⟩ := ne
  let P := emptyOrder t (has_empty t hx)
  have eval (φ : Formula) (hφ : φ ∈ axioms) := (pure_iff P φ
    (axioms_closed φ hφ).1 (axioms_closed φ hφ).2).mp (h φ hφ)
  refine ⟨t,omega_mem t (eval infinity (by simp [axioms])) (eval natSep (by simp [axioms])),
    ?_,?_,?_,?_⟩
  · have k : ∀ x ∈ M, ∀ y ∈ M, ∃ z ∈ M, BaseFormula.Unordered M x y z :=
      eval Clause.pairing.code (by simp [axioms])
    intro x hx y hy
    obtain ⟨z,hz,e⟩ := k x hx y hy
    rwa [← (BaseFormula.unordered_iff P hz).mp e]
  · have k : ∀ x ∈ M, ∃ y ∈ M, ∀ z ∈ M, z ∈ y ↔ ∃ w ∈ M, w ∈ x ∧ z ∈ w :=
      eval Clause.unions.code (by simp [axioms])
    intro a ha
    obtain ⟨b,hb,e⟩ := k a ha
    suffices b = sUnion a by rwa [← this]
    apply ZFSet.ext
    intro z
    rw [mem_sUnion]
    constructor
    · intro hz
      obtain ⟨w,_,hw,h⟩ := (e z (P.down hb hz)).mp hz
      exact ⟨w,hw,h⟩
    · rintro ⟨w,hw,h⟩
      have hm := P.down ha hw
      exact (e z (P.down hm h)).mpr ⟨w,hm,hw,h⟩
  · have k : ∀ x ∈ M, ∃ y ∈ M, ∀ z ∈ M, z ∈ y ↔ ∀ w ∈ M, w ∈ z → w ∈ x :=
      eval Clause.power.code (by simp [axioms])
    intro a ha
    obtain ⟨b,hb,e⟩ := k a ha
    exact ⟨b,hb,fun z hz => (e z hz).trans
      ⟨fun k _ hw => k _ (P.down hz hw) hw,fun k _ _ hw => k hw⟩⟩
  · let ent (a b f : Z) := ∃ z ∈ f, BaseFormula.Ordered M a b z
    have k : ∀ a ∈ M, ∃ b ∈ M, Ord b ∧ ∃ f ∈ M,
        (∀ x ∈ a, ∃ y ∈ b, ent x y f) ∧ ∀ x ∈ a, ∀ z ∈ a, ∀ y ∈ b,
          ent x y f → ent z y f → x = z :=
      eval enumeration (by simp [axioms])
    intro a ha
    obtain ⟨b,hb,ho,f,hf,u,v⟩ := k a ha
    have ek (x y : Z) : ent x y f ↔ pair x y ∈ f := by
      constructor
      · rintro ⟨z,hz,e⟩
        exact (BaseFormula.ordered_iff P (P.down hf hz)).mp e ▸ hz
      · intro hxy
        exact ⟨_,hxy,(BaseFormula.ordered_iff P (P.down hf hxy)).mpr rfl⟩
    simp_rw [ek] at u v
    exact ⟨b,hb,ord_iff.mp ho,f,hf,u,v⟩

theorem theory_sound (L : List Instance) (t : M.IsTransitive) (h : Satisfies M (theory L)) :
    Theory L M := by
  refine ⟨basic_of_axioms t (fun a ha => h a (List.mem_append_left _ ha)),fun s hs =>
    (sentence_agrees t s).mp (h _ (List.mem_append_right _ ?_))⟩
  exact List.mem_map.mpr ⟨_,hs,rfl⟩

theorem finite_sentences {p : Z → Prop} (h : ∀ᶠ M in finiteZFC, p M) :
    ∃ L : List Instance, Closed (theory L) ∧
      ∀ M : Z, M.IsTransitive → Satisfies M (theory L) → p M := by
  obtain ⟨L,k⟩ := finite_iff.mp h
  exact ⟨L,closed L,fun M t e => k M (theory_sound L t e)⟩

end IU1083.FO.Sentences
