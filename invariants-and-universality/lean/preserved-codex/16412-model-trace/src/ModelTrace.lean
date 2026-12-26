import OrdinaryFromModel

/-! The actual trace on each ground set. A subset is represented exactly
when it has an ordinary name. In a countable presentation a diagonal
subset of the old natural numbers is missing. -/
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU16410.ModelTrace
open NameProof Cardinal

variable (E : CohenExtension.{u}) (A : E.ground.obj)

def represented (s : Set (Members E.ground A)) : Prop :=
  ∃ y, E.extension.sub y (E.includeGround A) ∧
    ∀ x : Members E.ground A, x ∈ s ↔ E.extension.mem (E.includeGround x.val) y

def Full : Prop := ∀ s, represented E A s

def readName (a : E.ground.obj) : Set (Members E.ground A) :=
  {x | ∃ p, InG E p ∧ E.ground.atPair a x.val p}

theorem represented_iff (s : Set (Members E.ground A)) :
    represented E A s ↔ ∃ a, readName E A a = s := by
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨a,_,ha⟩ := ordinarySubsetNames_of_model E _ _ hy
    refine ⟨a,Set.ext fun x => ?_⟩
    rw [he,ha _ x.property]
    exact ⟨by rintro ⟨p,hp,h⟩; exact ⟨p,TraceRealization.condition_of_generic (E := E) hp,hp,h⟩,
      by rintro ⟨p,_,hp,h⟩; exact ⟨p,hp,h⟩⟩
  · rintro ⟨a,rfl⟩
    have hf : FO E.extension (fun s => ∃ p,
        E.extension.mem p (s 1) ∧ E.extension.atPair (s 2) (s 0) p) := by
      membership_formula
    obtain ⟨y,hy⟩ := separate hf (push E.generic fun _ => E.includeGround a) (E.includeGround A)
    refine ⟨y,fun _ h => ((hy _).mp h).1,?_⟩
    intro x
    rw [hy]
    constructor
    · rintro ⟨p,hp,h⟩
      exact ⟨(lift_mem E _ _).mpr x.property,_,hp,(lift_entry E _ _ _).mpr h⟩
    · rintro ⟨p',p,hp,h⟩
      obtain ⟨q,_,rfl⟩ := E.conditions _ hp
      exact ⟨q,hp,(lift_entry E _ _ _).mp h⟩

theorem full_iff : Full E A ↔ Function.Surjective (readName E A) :=
  forall_congr' fun s => represented_iff E A s

def trace (y : Members E.extension (E.extension.power (E.includeGround A))) :
    Set (Members E.ground A) := {x | E.extension.mem (E.includeGround x.val) y.val}

theorem trace_injective : Function.Injective (trace E A) := by
  intro y z he
  apply Subtype.ext
  apply E.extension.laws.ext
  intro w
  have h (a : Members E.extension (E.extension.power (E.includeGround A))) (hw : E.extension.mem w a.val) :
      ∃ x : Members E.ground A, E.includeGround x.val = w := by
    obtain ⟨x,hx,h'⟩ := (E.membership _ _).mp ((E.extension.laws.power_spec _ _).mp a.property _ hw)
    exact ⟨⟨x,hx⟩,h'⟩
  constructor
  · intro hw
    obtain ⟨x,rfl⟩ := h y hw
    exact (Set.ext_iff.mp he x).mp hw
  · intro hw
    obtain ⟨x,rfl⟩ := h z hw
    exact (Set.ext_iff.mp he x).mpr hw

theorem trace_range : Set.range (trace E A) = {s | represented E A s} := by
  ext s
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,(E.extension.laws.power_spec _ _).mp y.property,fun _ => Iff.rfl⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨⟨y,(E.extension.laws.power_spec _ _).mpr hy⟩,Set.ext fun x => (h x).symm⟩

variable {E A}

theorem Full.power (h : Full E A) :
    #(Set (Members E.ground A)) =
      #(Members E.extension (E.extension.power (E.includeGround A))) := by
  symm
  refine mk_congr (Equiv.ofBijective (trace E A) ⟨trace_injective E A,?_⟩)
  intro s
  change s ∈ Set.range (trace E A)
  rw [trace_range]
  exact h s

theorem Full.restrict {B} (h : Full E A) (hB : E.ground.sub B A) : Full E B := by
  intro s
  let f : Members E.ground B → Members E.ground A := fun x => ⟨_,hB _ x.property⟩
  have hi : Function.Injective f := fun _ _ eq => Subtype.ext (congrArg (fun x : Members E.ground A => x.val) eq)
  obtain ⟨a,ha⟩ := (represented_iff E A _).mp (h (f '' s))
  apply (represented_iff E B _).mpr
  refine ⟨a,Set.ext fun x => ?_⟩
  change f x ∈ readName E A a ↔ x ∈ s
  rw [ha]
  exact ⟨by rintro ⟨y,hy,he⟩; exact hi he ▸ hy, fun h => ⟨_,h,rfl⟩⟩

variable (M : ZFCModel.{u})

def numeral : Nat → M.obj
  | 0 => M.empty
  | n+1 => M.succ (numeral n)

theorem numeral_mem (n : Nat) : M.mem (numeral M n) M.omega := by
  induction n with
  | zero => exact M.laws.infinity.1.1
  | succ n ih => exact M.laws.infinity.1.2 _ ih

def natCode (n : Nat) : Members M M.omega := ⟨_,numeral_mem M n⟩

theorem natCode_injective : Function.Injective (natCode M) := by
  have lt (m n : Nat) (h : m < n) : M.mem (numeral M m) (numeral M n) := by
    induction h with
    | refl => exact (succ_spec (M := M) _ _).mpr (.inr rfl)
    | step _ ih => exact (succ_spec (M := M) _ _).mpr (.inl ih)
  intro m n he
  have e : numeral M m = numeral M n := congrArg Subtype.val he
  rcases lt_trichotomy m n with h|h|h
  · have h' := lt _ _ h
    rw [e] at h'
    exact (not_self M _ h').elim
  · exact h
  · have h' := lt _ _ h
    rw [e] at h'
    exact (not_self M _ h').elim

/-- No ambient cardinal comparison is used in this diagonal argument. -/
theorem missing_subset (hc : CountableModel E.ground) :
    ∃ s : Set (Members E.ground E.ground.omega), ¬ represented E E.ground.omega s := by
  obtain ⟨e,he⟩ := hc
  let s : Set (Members E.ground E.ground.omega) :=
    {x | ∃ n, natCode E.ground n = x ∧ x ∉ readName E E.ground.omega (e n)}
  refine ⟨s,?_⟩
  intro hs
  obtain ⟨a,ha⟩ := (represented_iff E _ _).mp hs
  obtain ⟨n,rfl⟩ := he a
  have hn : natCode E.ground n ∉ s := by
    rintro ⟨m,hm,hout⟩
    obtain rfl := natCode_injective _ hm
    apply hout
    rw [ha]
    exact ⟨m,rfl,hout⟩
  exact hn ⟨n,rfl,fun h => hn (ha ▸ h)⟩


theorem Full.nat_surjective (h : Full E E.ground.omega) :
    Function.Surjective (natCode E.ground) := by
  obtain ⟨y,hy,he⟩ := h (Set.range (natCode E.ground))
  have hω := (E.preserve E.ccc).omega
  have hit (n) : E.extension.mem (E.includeGround (numeral E.ground n)) y :=
    (he (natCode _ n)).mp ⟨n,rfl⟩
  have hall : E.extension.inductiveSet y := by
    have hz : E.includeGround E.ground.empty = E.extension.empty := by
      apply E.extension.laws.ext
      intro x
      rw [E.membership]
      exact ⟨by rintro ⟨z,hz,_⟩; exact (E.ground.laws.empty_spec z hz).elim,
        fun hx => (E.extension.laws.empty_spec x hx).elim⟩
    refine ⟨hz ▸ (show E.extension.mem (E.includeGround E.ground.empty) y from hit 0), ?_⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := (E.membership _ _).mp (hy x hx)
    obtain ⟨n,hn⟩ := (he ⟨i,hi⟩).mpr hx
    have ei : numeral E.ground n = i := congrArg Subtype.val hn
    subst i
    have hs (z) : E.includeGround (E.ground.succ z) = E.extension.succ (E.includeGround z) := by
      apply E.extension.laws.ext
      intro w
      rw [E.membership,succ_spec (M := E.extension),E.membership]
      constructor
      · rintro ⟨r,hr,rfl⟩
        rcases (succ_spec (M := E.ground) _ _).mp hr with hr|rfl
        · exact .inl ⟨r,hr,rfl⟩
        · exact .inr rfl
      · rintro (⟨r,hr,rfl⟩|rfl)
        · exact ⟨_,(succ_spec (M := E.ground) _ _).mpr (.inl hr),rfl⟩
        · exact ⟨_,(succ_spec (M := E.ground) _ _).mpr (.inr rfl),rfl⟩
    rw [← hs]
    exact hit (n+1)
  have sur : Function.Surjective (natCode E.ground) := by
    intro x
    exact (he x).mpr (E.extension.laws.infinity.2 _ hall _
      (hω ▸ (lift_mem E _ _).mpr x.property))
  exact sur

theorem Full.standard_omega (h : Full E E.ground.omega) :
    #(Members E.ground E.ground.omega) = ℵ₀ := by
  have sur := h.nat_surjective
  simpa only [mk_nat, lift_uzero, lift_aleph0] using
    (mk_congr_lift (Equiv.ofBijective (natCode E.ground) ⟨natCode_injective _,sur⟩)).symm

end IU16410.ModelTrace
