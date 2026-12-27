import IU13BNames

/-! Finite clopen table numbers. The lookup index is little endian,
as in the commitment test of the original R. Width is least and is
characterized solely on the standard integer sample points. -/
noncomputable section
namespace IU13B.Tables
open PiNat Set
open scoped Classical

def sample (m : ℕ) : C := fun i => m.testBit i

def Same (d : ℕ) (x y : C) := ∀ i < d, x i = y i

variable {n : ℕ} (t : Term n)

def UniformAt (d : ℕ) : Prop := ∀ x y, Same d x y → t x = t y

theorem near (x : C) : ∃ d : ℕ, ∀ y : C, Same d y x → t y = t x := by
  have cl : IsClosed (t ⁻¹' {t x})ᶜ :=
    ((isOpen_discrete _).preimage t.continuous).isClosed_compl
  obtain ⟨d,h⟩ := exists_disjoint_cylinder cl (x := x) (by simp)
  refine ⟨d,fun y k => ?_⟩
  by_contra ne
  exact disjoint_left.mp h ne (mem_cylinder_iff.mpr k)

theorem uniform : ∃ d, UniformAt t d := by
  choose w hw using near t
  let U (x : C) := cylinder x (w x)
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U
    (fun x => isOpen_cylinder _ _ _) (fun x _ => mem_iUnion.mpr ⟨x,self_mem_cylinder _ _⟩)
  refine ⟨F.sup w,fun x y hxy => ?_⟩
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hF (mem_univ x))
  obtain ⟨hzF,hxz⟩ := mem_iUnion.mp hz
  have a := mem_cylinder_iff.mp hxz
  exact (hw z x a).trans (hw z y (fun i hi =>
    (hxy i (hi.trans_le (Finset.le_sup hzF))).symm.trans (a i hi))).symm

theorem trunc (d : ℕ) (x : C) : Same d (sample (pack d x).val) x := pack_read x d

def OnSamples (d : ℕ) : Prop :=
  ∀ a b, Same d (sample a) (sample b) → t (sample a) = t (sample b)

theorem samples_iff (d : ℕ) : OnSamples t d ↔ UniformAt t d := by
  constructor
  · intro h x y e
    obtain ⟨m,u⟩ := uniform t
    let k := max d m
    have a := trunc k x
    have b := trunc k y
    have ex := u _ _ (fun i hi => a i (hi.trans_le (le_max_right d m)))
    have ey := u _ _ (fun i hi => b i (hi.trans_le (le_max_right d m)))
    refine ex.symm.trans ((h _ _ ?_).trans ey)
    intro i hi
    have l : i < k := hi.trans_le (le_max_left _ _)
    exact (a i l).trans ((e i hi).trans (b i l).symm)
  · exact fun h a b => h (sample a) (sample b)

def depth := Nat.find (uniform t)

theorem least (d : ℕ) :
    depth t = d ↔ OnSamples t d ∧ ∀ k < d, ¬ OnSamples t k := by
  simp only [samples_iff]
  constructor
  · rintro rfl
    exact ⟨Nat.find_spec (uniform t),fun _ k => Nat.find_min (uniform t) k⟩
  · rintro ⟨a,b⟩
    exact le_antisymm (Nat.find_min' (uniform t) a)
      (le_of_not_gt fun h => b _ h (Nat.find_spec (uniform t)))

abbrev Row := ℕ × List ℕ

def row : Row := (depth t,List.ofFn fun j : Fin (2 ^ depth t) => (t (sample j.val)).val)

def lookup (r : Row) (x : C) : ℕ := r.2[(pack r.1 x).val]?.getD 0

theorem correct (x : C) : lookup (row t) x = (t x).val := by
  have a : UniformAt t (depth t) := Nat.find_spec (uniform t)
  have h := a _ _ (trunc (depth t) x)
  simp [lookup,row,(pack (depth t) x).isLt,h]

theorem row_inj : Function.Injective (row (n := n)) := by
  intro u v h
  exact ContinuousMap.ext fun x => Fin.ext (by rw [← correct u,← correct v,h])

def rows (s : Stem) : List Row :=
  List.ofFn fun j : Fin s.len => row (s.run j.val j.isLt)

theorem rows_inj : Function.Injective rows := by
  rintro ⟨l,s⟩ ⟨m,u⟩ eq
  have e : l = m := by simpa [rows] using congrArg List.length eq
  subst m
  have h : s = u := by
    funext i hi
    apply row_inj
    simpa [rows,hi] using congrArg (fun a : List Row => a[i]?) eq
  rw [h]

def number : Stem ↪ ℕ := ⟨fun s => Encodable.encode (rows s),
  Encodable.encode_injective.comp rows_inj⟩

theorem decode (s : Stem) :
    Encodable.decode (number s) = some (rows s) :=
  Encodable.encodek _

theorem run (s : Stem) {i : ℕ} (hi : i < s.len) (x : C) :
    ∃ r, (rows s)[i]? = some r ∧ lookup r x = (s.pad i x).val := by
  refine ⟨row (s.run i hi),by simp [rows,hi],?_⟩
  rw [correct,s.pad_eq i hi]

end IU13B.Tables
