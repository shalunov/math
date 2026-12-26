import IU1643Sentences
import Comparisons

namespace InvariantsUniversality.FixedMoving.FOL
open Cardinal InvariantsUniversality.MissingColors
universe u
noncomputable section

variable {K : Type u} (i : K ↪ Z.{u})
abbrev carrier := ZFSet.range i
def unaryCode (h : K → K) := graph i (fun x => i (h x))
def binaryCode (a : K → K → K) := graph i (fun x => unaryCode i (a x))

theorem read_unary (h : K → K) (x : K) :
    valAt (unaryCode i h) (i x) = i (h x) := read_graph i.injective _ x

theorem read_binary (a : K → K → K) (x y : K) :
    mul (binaryCode i a) (i x) (i y) = i (a x y) := by
  unfold mul binaryCode
  rw [read_graph i.injective, read_unary]

theorem unary_endo (h : K → K) : Endo (carrier i) (unaryCode i h) := by
  intro x hx
  obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hx
  rw [read_unary]
  exact ZFSet.mem_range_self _

theorem binary_closed (a : K → K → K) : Closed (carrier i) (binaryCode i a) := by
  intro x hx y hy
  obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hx
  obtain ⟨y,rfl⟩ := ZFSet.mem_range.mp hy
  rw [read_binary]
  exact ZFSet.mem_range_self _

theorem inj_code {h : K → K} (hinj : Function.Injective h) :
    Inj (carrier i) (unaryCode i h) := by
  intro x hx y hy eq
  obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hx
  obtain ⟨y,rfl⟩ := ZFSet.mem_range.mp hy
  rw [read_unary,read_unary] at eq
  exact congrArg i (hinj (i.injective eq))

theorem inf_carrier (hk : ℵ₀ ≤ #K) : Inf (carrier i) := by
  obtain ⟨p⟩ : Nonempty (Option K ≃ K) := Cardinal.eq.mp (by
    rw [mk_option]
    exact Cardinal.add_eq_left hk (one_lt_aleph0.le.trans hk))
  let s (x : K) := p (some x)
  have hs : Function.Injective s := fun _ _ h => Option.some.inj (p.injective h)
  refine ⟨unaryCode i s,unary_endo i s,inj_code i hs,i (p none),ZFSet.mem_range_self _,?_⟩
  intro x hx he
  obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hx
  rw [read_unary] at he
  cases (show some x = none from p.injective (i.injective he))

def Realizes (K : Type u) (b : Bool) :=
  ∃ f : K → K → K, ∀ a : K → K → K, ∃ h : K → K,
    (b = true → Function.Injective h) ∧ ∀ x y, f (h x) (h y) =
      (if b then h (a x y) else a x y)

theorem fixed_iff : Realizes K false ↔ CommonSierpinski K := by
  simp [Realizes,CommonSierpinski]

theorem moving_iff : Realizes K true ↔ ModelUniversal K := by
  constructor
  · rintro ⟨f,H⟩
    refine ⟨f, fun a => ?_⟩
    obtain ⟨h,hi,r⟩ := H a
    exact ⟨⟨h,hi rfl⟩,r⟩
  · rintro ⟨f,H⟩
    refine ⟨f, fun a => ?_⟩
    obtain ⟨h,r⟩ := H a
    exact ⟨h,fun _ => h.injective,r⟩

theorem decode {a : Z.{u}} (h : Closed (carrier i) a) :
    ∃ g : K → K → K, ∀ x y, i (g x y) = mul a (i x) (i y) := by
  have eq (x y : K) := ZFSet.mem_range.mp (h (i x) (ZFSet.mem_range_self x)
    (i y) (ZFSet.mem_range_self y))
  exact ⟨fun x y => (eq x y).choose,fun x y => (eq x y).choose_spec⟩

/-- Quantification over *all* sets representing tables and maps agrees
with the external function quantifiers, including arbitrary guests. -/
theorem interpretation (b : Bool) : Universal (carrier i) b ↔ Realizes K b := by
  constructor
  · rintro ⟨f,hf,H⟩
    obtain ⟨F,hF⟩ := decode i hf
    refine ⟨F,fun a => ?_⟩
    obtain ⟨h,hh,hinj,r⟩ := H _ (binary_closed i a)
    have eq (x : K) := ZFSet.mem_range.mp (hh (i x) (ZFSet.mem_range_self x))
    let g := fun x => (eq x).choose
    have hg (x : K) : i (g x) = valAt h (i x) := (eq x).choose_spec
    refine ⟨g,?_,?_⟩
    · intro hb x y e
      exact i.injective (hinj hb _ (ZFSet.mem_range_self x) _ (ZFSet.mem_range_self y)
        ((hg x).symm.trans ((congrArg i e).trans (hg y))))
    · intro x y
      apply i.injective
      rw [hF,hg,hg,r _ (ZFSet.mem_range_self x) _ (ZFSet.mem_range_self y),read_binary]
      cases b <;> simp only [hg, Bool.false_eq_true, ite_false, ite_true]
  · rintro ⟨F,H⟩
    refine ⟨binaryCode i F, binary_closed i F,fun a ha => ?_⟩
    obtain ⟨A,hA⟩ := decode i ha
    obtain ⟨g,hi,r⟩ := H A
    refine ⟨unaryCode i g,unary_endo i g, fun hb => inj_code i (hi hb),?_⟩
    intro x hx y hy
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hx
    obtain ⟨y,rfl⟩ := ZFSet.mem_range.mp hy
    rw [read_unary,read_unary,read_binary,r,← hA]
    cases b <;> simp only [read_unary, Bool.false_eq_true, ite_false, ite_true]

def labelCode (k : Cardinal.{u}) : Label k ↪ Z.{u} :=
  ⟨fun x => (Ordinal.typein (α := Label k) (· < ·) x).toZFSet,
   fun _ _ h => Ordinal.typein_injective (α := Label k) (· < ·)
      (Ordinal.toZFSet_injective h)⟩

theorem consequence {b : Bool} (d : Proof ZFC (comparison b))
    {k : Cardinal.{u}} (hk : ℵ₀ ≤ k) :
    Realizes (Label k) b → Realizes (Label k) (!b) := by
  let i := labelCode k
  let e : Env.{u} := fun _ => ∅
  have h := (sat_comparison e b).mp (sound sat_zfc d e)
  exact fun yes => (interpretation i _).mp (h (carrier i)
    (inf_carrier i (hk.trans_eq (label_card _).symm)) ((interpretation i _).mpr yes))

/-- Neither of the two closed infinite-carrier sentences has a derivation.
The countermodels use the same ZFSet universe. No consistency or transitive
model hypothesis occurs in this theorem. -/
theorem zfc_nonprovability :
    (¬ Proof ZFC (comparison false)) ∧ (¬ Proof ZFC (comparison true)) := by
  obtain ⟨h₀,n₀⟩ := countable_witness.{0}
  obtain ⟨hk,_,hm,ns⟩ := beth_omega_witness.{0}
  exact ⟨fun d => n₀ (moving_iff.mp (consequence d le_rfl (fixed_iff.mpr h₀))),
    fun d => ns (separate_of_common (fixed_iff.mp
       (consequence d hk.aleph0_le (moving_iff.mpr hm))))⟩

end
end InvariantsUniversality.FixedMoving.FOL
