import PID.WeakLower

/-! Packing a finite or countable bounded-arity family without output reuse.
Symbols tag all inputs. Positions past the true arity get a dummy name.
Each input label retains the original name as well as the weak labels for
all symbols and positions. Output labels only need the injective relabeling. -/

open Cardinal
open scoped Classical
universe u
namespace PIDVariant
noncomputable section
variable {P : Signature.{u}} {r : ℕ} {a b q : Cardinal.{u}}

def outputSort (P : Signature.{u}) (s : P.sorts) : Prop := ∃ f, P.output f = s

abbrev Arguments (A : Sets P a) := Σ f : P.Sym, ∀ i, A.X (P.input f i)

section Packing
variable [Countable P.Sym] (A : Sets P a) (ha : ℵ₀ ≤ a)

def tagLetter (P : Signature.{u}) [Countable P.Sym] (ha : ℵ₀ ≤ a) :
    (P.Sym × Letters a) ↪ Letters a :=
  lettersEmbed (by
    rw [mk_prod, lift_id, lift_id, mk_ord_toType]
    exact (mul_le_mul' (mk_le_aleph0.trans ha) le_rfl).trans_eq (Cardinal.mul_eq_self ha))

def pad (r : ℕ) (x : Arguments A) (j : Fin r) : Letters a :=
  tagLetter P ha (x.1, if h : j.val < P.arity x.1 then
    lettersEmbed (A.size (P.input x.1 ⟨j.val,h⟩)) (x.2 ⟨j.val,h⟩) else letter ha)

theorem pad_injective (hr : 0 < r) (hn : ∀ f, P.arity f ≤ r) :
    Function.Injective (pad A ha r) := by
  rintro ⟨f, x⟩ ⟨g, y⟩ he
  have hfg : f = g :=
    congrArg Prod.fst ((tagLetter P ha).injective (congrFun he ⟨0, hr⟩))
  subst g
  apply congrArg (Sigma.mk f)
  funext i
  have hj := congrArg Prod.snd ((tagLetter P ha).injective
    (congrFun he ⟨i.val, i.isLt.trans_le (hn f)⟩))
  exact (lettersEmbed (A.size (P.input f i))).injective (by simpa only [dite_eq_left i.isLt] using hj)

def packedArray (r : ℕ) : WeakArray r a :=
  Function.extend (pad A ha r) (fun x =>
    lettersEmbed (A.size (P.output x.1)) (A.op x.1 x.2)) (fun _ => letter ha)

theorem packedArray_apply (hr : 0 < r) (hn : ∀ f, P.arity f ≤ r) (x : Arguments A) :
    packedArray A ha r (pad A ha r x) =
      lettersEmbed (A.size (P.output x.1)) (A.op x.1 x.2) :=
  (pad_injective A ha hr hn).extend_apply _ _ _

end Packing

abbrev Profile (P : Signature.{u}) (r : ℕ) (b : Cardinal.{u}) :=
  Letters b × (P.Sym × Fin r → Letters b)

def outputProfile (P : Signature.{u}) (r : ℕ) (x : Letters b) : Profile P r b :=
  (x, fun _ => x)

theorem profile_card (P : Signature.{u}) [Countable P.Sym] (r : ℕ) (hb : ℵ₀ ≤ b)
    (hp : b ^ ℵ₀ = b) : #(Profile P r b) ≤ b := by
  have ht : #(P.Sym × Fin r → Letters b) ≤ b := by
    rw [mk_arrow, lift_id, lift_id, mk_ord_toType]
    exact (power_le_power_left (ne_of_gt (aleph0_pos.trans_le hb)) mk_le_aleph0).trans_eq hp
  rw [Profile, mk_prod, lift_id, lift_id, mk_ord_toType]
  exact (mul_le_mul' le_rfl ht).trans_eq (Cardinal.mul_eq_self hb)

def profileArg (f : P.Sym) (v : Fin (P.arity f) → Profile P r b) (j : Fin r) : Letters b :=
  if h : j.val < P.arity f then (v ⟨j.val,h⟩).2 (f,j)
  else (v ⟨0, P.positive f⟩).2 (f,j)

variable [Countable P.Sym]

def profileHost (P : Signature.{u}) [Countable P.Sym] (hb : ℵ₀ ≤ b) (hp : b ^ ℵ₀ = b)
    (H : WeakArray r b) : Sets P b where
  X _ := Profile P r b
  size _ := profile_card P r hb hp
  inh _ := ⟨outputProfile P r (letter hb)⟩
  op f v := outputProfile P r (H (profileArg f v))

section Read
variable (A : Sets P a) (ha : ℵ₀ ≤ a)
    (L : Fin r → Letters a → Letters b) (E : Letters a ↪ Letters b)

def profileLabel (s : P.sorts) (x : A.X s) : Profile P r b :=
  let z := lettersEmbed (A.size s) x
  if outputSort P s then outputProfile P r (E z)
  else (E z, fun p => L p.2 (tagLetter P ha (p.1,
      if p.2.val < P.arity p.1 then z else letter ha)))

theorem profileLabel_injective (s : P.sorts) :
    Function.Injective (profileLabel A ha L E s) := by
  intro x y he
  apply (lettersEmbed (A.size s)).injective
  apply E.injective
  have hh := congrArg Prod.fst he
  by_cases hs : outputSort P s <;> simpa only [profileLabel, hs, ite_true, ite_false, outputProfile] using hh

theorem profileArg_label (hn : NoOutputReused P)
    (f : P.Sym) (x : ∀ i, A.X (P.input f i)) :
    profileArg f (fun i => profileLabel A ha L E (P.input f i) (x i)) =
      fun j => L j (pad A ha r ⟨f,x⟩ j) := by
  have hin (i : Fin (P.arity f)) : ¬ outputSort P (P.input f i) :=
    fun ⟨g, hg⟩ => hn g f i hg
  funext j
  by_cases hj : j.val < P.arity f
  · simp only [profileArg, dite_eq_left hj, profileLabel, ite_eq_right (hin _), ite_eq_left hj, pad]
  · simp only [profileArg, dite_eq_right hj, profileLabel, ite_eq_right (hin _), ite_eq_right hj, pad]

end Read

theorem WeakCover.toSet (h : WeakCover r a b q) (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    (hp : b ^ ℵ₀ = b) (hn : HasLargestArity P r) (hno : NoOutputReused P) :
    SetCover P a b q := by
  obtain ⟨hm, f₀, hf⟩ := hn
  have hr : 0 < r := hf ▸ P.positive f₀
  obtain ⟨I, hi, host, hh⟩ := h
  refine ⟨I, hi, fun i => profileHost P (ha.trans hab) hp (host i), fun A => ?_⟩
  obtain ⟨i, L, E, he⟩ := hh (packedArray A ha r)
  refine ⟨i, fun s => ⟨profileLabel A ha L E s, profileLabel_injective A ha L E s⟩,
    fun f x => ?_⟩
  change outputProfile P r (host i (profileArg f
    (fun j => profileLabel A ha L E (P.input f j) (x j)))) =
      profileLabel A ha L E (P.output f) (A.op f x)
  rw [profileArg_label A ha L E hno, he, packedArray_apply A ha hr hm]
  simp only [profileLabel, ite_eq_left (show outputSort P (P.output f) from ⟨f,rfl⟩)]

theorem weak_cover_iff_set (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hp : b ^ ℵ₀ = b)
    (hn : HasLargestArity P r) (hno : NoOutputReused P) (q : Cardinal.{u}) :
    WeakCover r a b q ↔ SetCover P a b q := by
  refine ⟨fun h => h.toSet ha hab hp hn hno, fun h => ?_⟩
  obtain ⟨f,hf⟩ := hn.2
  exact hf ▸ h.toWeak ha f

theorem weak_eq_set (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hp : b ^ ℵ₀ = b)
    (hn : HasLargestArity P r) (hno : NoOutputReused P) :
    WeakNumber r a b = SetNumber P a b :=
  congrArg sInf (Set.ext (weak_cover_iff_set ha hab hp hn hno))

#print axioms weak_cover_iff_set
#print axioms weak_eq_set

end
end PIDVariant
