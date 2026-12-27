import IU222CompactDigitAdditivity

/-! An actual model-coded dyadic cut, with arbitrarily precise internally
finite brackets, for the normalized upper counts. For nonclosed regions this
is the count limit of their prefix closure, not their Borel probability. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU222FO.DigitPredictor
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 10400000
set_option maxRecDepth 7000

theorem normalized_hit_refines {P : Real M → Prop} (p : Region M P) (n k d : N M) :
    stretch (size P (plus n d)) k ≤ stretch (stretch (size P n) k) d := by
  have u : size P (plus n d) ≤ size (PrefixHull P n) (plus n d) :=
    size_mono p (prefixHullR p n) _ (fun x h => ⟨x,rfl,h⟩)
  rw [size_scale (prefixHullR p n) (prefixHullL P n),prefixHull_count] at u
  rw [stretch_swap (size P n) k d]
  exact stretch_mono _ u

def StrictUpper (P : Real M → Prop) (k b : N M) :=
  ∃ h, stretch (size P h) k < stretch b h

def GuaranteedLower (P : Real M → Prop) (k b : N M) :=
  ∀ h, stretch b h ≤ stretch (size P h) k

theorem upper_at_later {P : Real M → Prop} (p : Region M P) {n m k b : N M}
    (le : n ≤ m) (u : stretch (size P n) k < stretch b n) :
    stretch (size P m) k < stretch b m := by
  obtain ⟨d,rfl⟩ := apart le
  rw [stretch_assoc]
  exact llt (normalized_hit_refines p n k d) (stretch_lt d u)

theorem strictUpper_iff_not_lower (P : Real M → Prop) (k b : N M) :
    StrictUpper P k b ↔ ¬GuaranteedLower P k b := by
  constructor
  · rintro ⟨n,h⟩ g
    exact nlt (g n) h
  · intro h
    obtain ⟨n,e⟩ := not_forall.mp h
    exact ⟨n,(total _ _).resolve_left e⟩

theorem familySizeD {Γ : Type u} {A : Ctx M Γ} {i h : Γ → N M}
    {F : N M → Real M → Prop} (f : ChoiceDef M F) (a : Num A i) (v : Num A h) :
    Num A (fun g => size (F (i g)) (h g)) := by
  unfold size
  apply countD
  unfold Family slice
  let w := Num.norm (V.last A)
  apply D.exR
  let x := RV.view (V.last A.up)
  exact (w.up.eq (cylD x v.up.up)).and (f a.up.up x)

theorem strictUpperD {Γ : Type u} {A : Ctx M Γ} {i k b : Γ → N M}
    {F : N M → Real M → Prop} (f : ChoiceDef M F) (a : Num A i) (q : Num A k) (c : Num A b) :
    D A (fun g => StrictUpper (F (i g)) (k g) (b g)) := by
  apply D.exN
  let n := Num.norm (V.last A)
  exact (stretchD (familySizeD f a.up n) q.up).lt (stretchD c.up n)

theorem lowerD {Γ : Type u} {A : Ctx M Γ} {i k b : Γ → N M}
    {F : N M → Real M → Prop} (f : ChoiceDef M F) (a : Num A i) (q : Num A k) (c : Num A b) :
    D A (fun g => GuaranteedLower (F (i g)) (k g) (b g)) := by
  apply D.allN
  let n := Num.norm (V.last A)
  exact (stretchD c.up n).le (stretchD (familySizeD f a.up n) q.up)

theorem lower_monotone {P : Real M → Prop} {k b c : N M}
    (h : GuaranteedLower P k c) (le : b ≤ c) : GuaranteedLower P k b :=
  fun n => ll (stretch_mono n le) (h n)

def FloorBracket (P : Real M → Prop) (k b : N M) :=
  GuaranteedLower P k b ∧ ¬GuaranteedLower P k (S b)

theorem floorD {Γ : Type u} {A : Ctx M Γ} {i k b : Γ → N M}
    {F : N M → Real M → Prop} (f : ChoiceDef M F) (a : Num A i) (q : Num A k) (c : Num A b) :
    D A (fun g => FloorBracket (F (i g)) (k g) (b g)) :=
  (lowerD f a q c).and (lowerD f a q c.s).neg

theorem floor_exists {P : Real M → Prop} (p : Region M P) (k : N M) :
    ∃ b, FloorBracket P k b := by
  have h : LocalPred M (GuaranteedLower P k) :=
    fun b => lowerD (F:=fun _ => P) (fun _ x => p x) (Num.const 0) (Num.const k) b
  apply max_index h
  · intro n
    rw [zero_stretch]
    exact zle _
  · refine ⟨S (pow k),fun b g => ?_⟩
    exact ltS.mpr (cancel_stretch (ll (g k) (stretch_mono k (size_le p k))))

theorem floor_unique {P : Real M → Prop} {k b c : N M}
    (h : FloorBracket P k b) (g : FloorBracket P k c) : b = c := by
  rcases total b c with (e|l)|l
  · exact e
  · exact (h.2 (lower_monotone g.1 (Sle.mpr l))).elim
  · exact (g.2 (lower_monotone h.1 (Sle.mpr l))).elim

def floorAt (P : Real M → Prop) (k : N M) := pick 0 (FloorBracket P k)

theorem floor_spec {P : Real M → Prop} (p : Region M P) (k : N M) :
    FloorBracket P k (floorAt P k) := by
  obtain ⟨b,h⟩ := floor_exists p k
  rw [floorAt,pick_spec h (fun _ g => floor_unique g h)]
  exact h

theorem floorValueD {Γ : Type u} {A : Ctx M Γ} {i k : Γ → N M} {F : N M → Real M → Prop}
    (f : ChoiceDef M F) (a : Num A i) (q : Num A k) :
    Num A (fun g => floorAt (F (i g)) (k g)) :=
  Num.pick (floorD f a.up q.up (Num.norm (V.last A)))

/-- Normalized counts on all late levels occupy one interval of dyadic
    width 2^(-k), with its lower endpoint valid at every level. -/
theorem floor_bracket_at_all_late_levels {P : Real M → Prop} (p : Region M P) (k : N M) :
    let b := floorAt P k
    b ≤ pow k ∧ ∃ h, ∀ n, h ≤ n →
      stretch b n ≤ stretch (size P n) k ∧ stretch (size P n) k < stretch (S b) n := by
  dsimp only
  have f := floor_spec p k
  obtain ⟨h,l⟩ := (strictUpper_iff_not_lower _ _ _).mpr f.2
  exact ⟨cancel_stretch (ll (f.1 k) (stretch_mono k (size_le p k))),
    h,fun n e => ⟨f.1 n,upper_at_later p e l⟩⟩

/-- A single actual real stores strict upper comparisons for every family
    member and every dyadic threshold. No external count over N M is used. -/
theorem dyadic_cut_bank {F : N M → Real M → Prop} (f : ChoiceDef M F) :
    ∃ B : Real M, ∀ i k b, Mark B i (cp k b) ↔ StrictUpper (F i) k b := by
  let v := Num.norm (V.root M)
  obtain ⟨B,h⟩ := mark_set (fun i w => StrictUpper (F i) (lo w) (hi w))
    (strictUpperD f v.lo v.hi.lo v.hi.hi)
  refine ⟨B,fun i k b => ?_⟩
  rw [h,lo_cp,hi_cp]

theorem dyadic_floor_table {F : N M → Real M → Prop} (f : ChoiceDef M F) :
    ∃ T : M.obj, ∀ i k, val M T (cp i k) = floorAt (F i) k := by
  let v := Num.norm (V.root M)
  obtain ⟨T,h⟩ := graph_exists (t:=fun w => floorAt (F (lo w)) (hi w))
    (floorValueD f v.lo v.hi)
  refine ⟨T,fun _ _ => ?_⟩
  rw [h.fun_eq]
  simp

end IU222FO.DigitPredictor
