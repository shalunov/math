import IUPrintedMissingFaceTables1794
import Assembly1795

/-! Compare a single §17.9.4 quotient with ordinary cardinalities.
Only the image of the quotient power object is counted as represented. -/
noncomputable section
namespace IU1795
open Cardinal Filter IU1631 IU1794 IU1794.Extension IU1632 EastonBV EastonBV.Name
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ q : Cardinal.{u}} {G : Generic M B}

abbrev size (M : Hull.{u}) (κ : Cardinal.{u}) := #(Trace M (Color κ))

/-- The ordinary minimum in the ground universe, at the *ground* parameter. -/
theorem groundNumbers (c : Conclusion G κ θ) : IU179.FaceNumbers κ θ := by
  intro n hn
  obtain ⟨I,_,_,X,hI,hg,_⟩ := c.faces n hn
  exact ⟨I,X,(mk_fintype I).trans (congrArg Nat.cast hI),
    fun i => (hg.axes i).le,hg.exactNumber⟩

theorem indexSize (A : Type u) (h : M.Countable) : #(Trace M A) ≤ ℵ₀ := by
  have : Countable (Trace M A) := (h.preimage (small_inj (α := A))).to_subtype
  exact mk_le_aleph0

theorem traceMono {A D : Type u} (h : #A ≤ #D) :
    ∀ᶠ M in club, #(Trace M A) ≤ #(Trace M D) := by
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h
  filter_upwards [diagonalS fun a : A => has (e a)] with M hm
  exact mk_le_of_injective (f := fun a : Trace M A => (⟨e a.val,hm _ a.property⟩ : Trace M D))
    (fun _ _ he => Subtype.ext (e.injective (congrArg Subtype.val he)))

theorem traceCardMono (h : θ ≤ κ) : ∀ᶠ M in club, size M θ ≤ size M κ :=
  traceMono ((mk_ord_toType θ).le.trans (h.trans (mk_ord_toType κ).symm.le))

theorem omegaSize (hm : Model G κ θ) : size M ℵ₀ = ℵ₀ := by
  obtain ⟨e⟩ := hm.naturals
  have he := lift_mk_eq.{u,0,0}.mpr ⟨e⟩
  rw [lift_uzero, mk_nat, lift_aleph0] at he
  exact he

/-- Read the elements of a single power object as sets of traced ordinals. -/
def support (G : Generic M B) (q : Cardinal.{u}) (a : Name B) : Set (Trace M (Color q)) :=
  {i | In G (checked B i.val) a}

def ImagePower (G : Generic M B) (q : Cardinal.{u}) :=
  {s : Set (Trace M (Color q)) // ∃ a : Name B, Own M a ∧ In G a (Power.name B q) ∧
    support G q a = s}

theorem support_ext (ex : Extensional G) (hp : FullPower G q) (hr : Roster G q)
    {a b : Name B} (ha : Own M a) (ia : In G a (Power.name B q))
    (hb : Own M b) (ib : In G b (Power.name B q)) :
    Same G a b ↔ support G q a = support G q b := by
  obtain ⟨_,_,h⟩ := hp
  refine ⟨fun e => Set.ext fun _ => ⟨fun il => In.move il (reflexive _ _) e,
    fun il => In.move il (reflexive _ _) (Same.symm e)⟩,fun eq => ?_⟩
  apply (value_eq (hx := ha) (hy := hb)).mp
  apply ex
  intro z
  induction z using Quotient.inductionOn with
  | _ w =>
    have go (x y : Name B) (hx : Own M x) (ix : In G x (Power.name B q))
        (e : support G q x = support G q y) (iw : In G w.val x) : In G w.val y := by
      obtain ⟨i,hi⟩ := (hr.2 _ w.property).mp
        ((h (value G x hx)).mp ix (value G w.val w.property) iw)
      have u : i ∈ support G q x := In.move iw hi (reflexive _ _)
      rw [e] at u
      exact In.move u (Same.symm hi) (reflexive _ _)
    exact ⟨go a b ha ia eq,go b a hb ib eq.symm⟩

/-- Use the donor's actual enumeration and its quotient equality proof. -/
theorem realizedPower (ex : Extensional G) (hp : FullPower G q) (hr : Roster G q)
    (s : RealizedSize G (Power.name B q) κ) :
    Nonempty (Trace M (Color κ) ≃ ImagePower G q) := by
  obtain ⟨hR,f,_,e,he⟩ := s
  choose hf heq using he
  have mem (i : Trace M (Color κ)) : In G (f i.val) (Power.name B q) := by
    have hi := (e i).property
    rw [heq] at hi
    exact hi
  let g : Trace M (Color κ) → ImagePower G q := fun i =>
    ⟨support G q (f i.val),f i.val,hf i,mem i,rfl⟩
  refine ⟨Equiv.ofBijective g ⟨?_,?_⟩⟩
  · intro i j eq
    apply e.injective
    apply Subtype.ext
    rw [heq,heq]
    exact value_eq.mpr ((support_ext ex hp hr (hf i) (mem i) (hf j) (mem j)).mpr
      (congrArg Subtype.val eq))
  · rintro ⟨_,a,ha,ia,rfl⟩
    obtain ⟨i,hi⟩ := e.surjective ⟨value G a ha,ia⟩
    have v : value G (f i.val) (hf i) = value G a ha :=
      (heq i).symm.trans (congrArg Subtype.val hi)
    exact ⟨i,Subtype.ext ((support_ext ex hp hr (hf i) (mem i) ha ia).mp (value_eq.mp v))⟩

theorem realSize (m : Model G κ θ) (c : Conclusion G κ θ) :
    #(ImagePower G ℵ₀) = size M κ :=
  (Cardinal.eq.mpr (realizedPower m.ext m.reals m.omega c.continuum)).symm

theorem powerSize (m : Model G κ θ) (c : Conclusion G κ θ) :
    #(ImagePower G κ) = size M (2 ^ κ) :=
  (Cardinal.eq.mpr (realizedPower m.ext m.subsets m.labels c.powerValues)).symm

def CompletePower (G : Generic M B) (q : Cardinal.{u}) : Prop :=
  Function.Surjective (Subtype.val : ImagePower G q → Set (Trace M (Color q)))

theorem imageLe : #(ImagePower G q) ≤ 2 ^ size M q :=
  (mk_subtype_le _).trans_eq mk_set

theorem CompletePower.count (h : CompletePower G q) :
    #(ImagePower G q) = 2 ^ size M q :=
  (Cardinal.eq.mpr ⟨Equiv.ofBijective _ ⟨Subtype.val_injective,h⟩⟩).trans mk_set

theorem traceContinuumLe (m : Model G κ θ) (c : Conclusion G κ θ) :
    size M κ ≤ 𝔠 := by
  rw [← realSize m c]
  exact imageLe.trans_eq (by rw [omegaSize m,two_power_aleph0])

theorem traceContinuum (m : Model G κ θ) (c : Conclusion G κ θ)
    (h : CompletePower G ℵ₀) : size M κ = 𝔠 := by
  rw [← realSize m c,h.count,omegaSize m,two_power_aleph0]

theorem tracePower (m : Model G κ θ) (c : Conclusion G κ θ)
    (h : CompletePower G κ) : size M (2 ^ κ) = 2 ^ size M κ :=
  (powerSize m c).symm.trans h.count

end IU1795
