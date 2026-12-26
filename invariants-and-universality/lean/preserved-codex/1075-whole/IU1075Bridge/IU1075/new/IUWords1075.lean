import IUBernoulli1075

/-! Equality of presented source words is locally constant in the bank parameter. -/
namespace IU1075.Source
open Monoid Filter InvariantsUniversality.JPCube
open scoped Classical Topology

def raw : Bool → Type
  | false => Bank.F₂
  | true => Multiplicative ℤ

instance rawGroup : ∀ i, Group (raw i)
  | false => inferInstanceAs (Group Bank.F₂)
  | true => inferInstanceAs (Group (Multiplicative ℤ))

instance rawCount : ∀ i, Countable (raw i)
  | false => inferInstanceAs (Countable Bank.F₂)
  | true => inferInstanceAs (Countable ℤ)

def project (r : Cantor) : ∀ i, raw i →* factor r i
  | false => QuotientGroup.mk' (Bank.bank r)
  | true => MonoidHom.id (Multiplicative ℤ)

theorem project_onto (r : Cantor) : ∀ i, Function.Surjective (project r i)
  | false => QuotientGroup.mk'_surjective (Bank.bank r)
  | true => Function.surjective_id

abbrev Letter := Σ i, raw i
abbrev StringRep := List Letter

def castLetter (r : Cantor) (a : Letter) : Σ i, factor r i :=
  ⟨a.1, project r a.1 a.2⟩

def value (r : Cantor) (w : StringRep) : CoprodI (factor r) :=
  (w.map fun a : Letter => CoprodI.of (project r a.1 a.2)).prod

theorem letter_read (r : Cantor) (a : Letter) :
    ∀ᶠ s in 𝓝 r, project s a.1 a.2 = 1 ↔ project r a.1 a.2 = 1 := by
  rcases a with ⟨_|_,x⟩
  · change Bank.F₂ at x
    change ∀ᶠ s in 𝓝 r, QuotientGroup.mk' (Bank.bank s) x = 1 ↔
      QuotientGroup.mk' (Bank.bank r) x = 1
    simp only [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    by_cases h : x ∈ Bank.bank r
    · exact ((Bank.bank_clopen x).2.eventually_mem h).mono fun _ hs => iff_of_true hs h
    · exact ((Bank.bank_clopen x).1.isOpen_compl.eventually_mem h).mono
        fun _ hs => iff_of_false hs h
  · exact Eventually.of_forall fun _ => Iff.rfl

def Alternates (w : StringRep) := w.IsChain fun a b => a.1 ≠ b.1

theorem repeat_index {w : StringRep} (h : ¬ Alternates w) :
    ∃ (u v : StringRep) (i : Bool) (x y : raw i), w = u ++ ⟨i,x⟩ :: ⟨i,y⟩ :: v := by
  induction w with
  | nil => exact (h List.isChain_nil).elim
  | cons a l ih =>
    cases l with
    | nil => exact (h (List.isChain_singleton _)).elim
    | cons b l =>
      by_cases he : a.1 = b.1
      · rcases a with ⟨i,x⟩
        rcases b with ⟨j,y⟩
        change i = j at he
        subst j
        exact ⟨[],l,i,x,y,rfl⟩
      · obtain ⟨u,v,i,x,y,e⟩ := ih fun m => h (List.isChain_cons_cons.mpr ⟨he,m⟩)
        exact ⟨a :: u,v,i,x,y,congrArg (List.cons a) e⟩

theorem reduced_test (r : Cantor) (w : StringRep) (h : Alternates w)
    (hn : ∀ a ∈ w, project r a.1 a.2 ≠ 1) : value r w = 1 ↔ w = [] := by
  let d : CoprodI.Word (factor r) := ⟨w.map (castLetter r), by
    rintro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hn b hb, (List.isChain_map _).mpr h⟩
  have hd : d.prod = value r w := by simp [d,CoprodI.Word.prod,value,Function.comp_def,castLetter]; rfl
  constructor
  · intro e
    have ed : d = CoprodI.Word.empty := CoprodI.Word.equiv.symm.injective
      (hd.trans (e.trans CoprodI.Word.prod_empty.symm))
    have : w.map (castLetter r) = [] := congrArg CoprodI.Word.toList ed
    exact List.map_eq_nil_iff.mp this
  · rintro rfl
    rfl

theorem value_read (r : Cantor) (w : StringRep) :
    ∀ᶠ s in 𝓝 r, value s w = 1 ↔ value r w = 1 := by
  induction w using WellFounded.induction (measure (fun l : StringRep => l.length)).wf with
  | h w ih =>
    by_cases alt : Alternates w
    · by_cases hn : ∀ a ∈ w, project r a.1 a.2 ≠ 1
      · have ha : ∀ᶠ s in 𝓝 r, ∀ a ∈ w.toFinset, project s a.1 a.2 ≠ 1 :=
          (eventually_all_finset _).mpr fun a ha => (letter_read r a).mono fun _ e h =>
            hn a (List.mem_toFinset.mp ha) (e.mp h)
        exact ha.mono fun s hs => (reduced_test s w alt fun a ha => hs a
          (List.mem_toFinset.mpr ha)).trans (reduced_test r w alt hn).symm
      · push Not at hn
        obtain ⟨a,ha,h⟩ := hn
        obtain ⟨u,v,rfl⟩ := List.append_of_mem ha
        have cut (s : Cantor) (e : project s a.1 a.2 = 1) :
            value s (u ++ a :: v) = value s (u ++ v) := by simp [value,e]
        have lt : (u ++ v).length < (u ++ a :: v).length := by simp
        filter_upwards [letter_read r a, ih (u ++ v) lt] with s e hs
        rw [cut r h, cut s (e.mpr h)]
        exact hs
    · obtain ⟨u,v,i,x,y,rfl⟩ := repeat_index alt
      have reduce (s : Cantor) :
          value s (u ++ ⟨i,x⟩ :: ⟨i,y⟩ :: v) = value s (u ++ ⟨i,x*y⟩ :: v) := by
        simp [value,mul_assoc]
      have lt : (u ++ (⟨i,x*y⟩ : Letter) :: v).length <
          (u ++ ⟨i,x⟩ :: ⟨i,y⟩ :: v).length := by simp
      filter_upwards [ih _ lt] with s hs
      rw [reduce r, reduce s]
      exact hs

theorem value_append (r : Cantor) (w v : StringRep) :
    value r (w ++ v) = value r w * value r v := by simp [value]

theorem inverse_word (w : StringRep) : ∃ v, ∀ r, value r v = (value r w)⁻¹ := by
  induction w with
  | nil => exact ⟨[],fun _ => inv_one.symm⟩
  | cons a l ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v ++ [⟨a.1,a.2⁻¹⟩],fun r => ?_⟩
    rw [value_append,hv]
    simp [value]

theorem value_onto (r : Cantor) : Function.Surjective (value r) := by
  intro y
  induction y using CoprodI.induction_on with
  | one => exact ⟨[],rfl⟩
  | of i y =>
    obtain ⟨x,rfl⟩ := project_onto r i y
    exact ⟨[⟨i,x⟩],by simp [value]⟩
  | mul a b ha hb =>
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := hb
    exact ⟨u ++ v,value_append r u v⟩

abbrev Name := SL × StringRep

def readName (r : Cantor) (w : Name) : Λ r := (w.1,value r w.2)

theorem readName_onto (r : Cantor) : Function.Surjective (readName r) := by
  rintro ⟨A,y⟩
  obtain ⟨v,rfl⟩ := value_onto r y
  exact ⟨(A,v),rfl⟩

theorem compare_read (r : Cantor) (u v : Name) :
    ∀ᶠ s in 𝓝 r, readName s u = readName s v ↔ readName r u = readName r v := by
  obtain ⟨w,hw⟩ := inverse_word u.2
  filter_upwards [value_read r (w ++ v.2)] with s h
  simp only [value_append, hw, inv_mul_eq_one] at h
  simp only [readName, Prod.mk.injEq, h]

theorem product_read (r : Cantor) (u v w : Name) :
    ∀ᶠ s in 𝓝 r, readName s u * readName s v = readName s w ↔
      readName r u * readName r v = readName r w := by
  simpa only [readName, value_append, Prod.mk_mul_mk] using
    compare_read r (u.1*v.1,u.2 ++ v.2) w

end IU1075.Source
