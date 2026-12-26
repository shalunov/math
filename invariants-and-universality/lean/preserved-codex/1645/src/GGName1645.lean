import GGDecision1645

/-! Lift the ground table witnesses on a fixed ordinal carrier.
The refinements of the input labels precede the ultrafilter step. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645.GG
open Cardinal IU1631 IU1632
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {a : Cardinal.{u}} {L : Law}

structure Model (B : Type u) [CompleteBooleanAlgebra B] (a : Cardinal.{u}) (L : Law) where
  T : GroundTest a L
  A : GTKey a → B
  e : T.X ↪ Color a

namespace Model
variable (g : Model B a L)

def decode : Color a → g.T.X := by
  let _ : Nonempty g.T.X := ⟨g.T.one⟩
  exact Function.invFun g.e

theorem decode_e (u : g.T.X) : g.decode (g.e u) = u := by
  let _ : Nonempty g.T.X := ⟨g.T.one⟩
  exact Function.leftInverse_invFun g.e.injective u

def pure (u : g.T.X) : Val B a := Test.atom (g.e u)

def invert (u : g.T.X) : Val B a :=
  sample g.A (g.T.inv_dep u).choose (fun σ => g.e (g.T.inv σ u))

def product (u v : g.T.X) : Val B a :=
  sample g.A (g.T.mul_dep u v).choose (fun σ => g.e (g.T.mul σ u v))

def group : GroupName B a where
  carrier x := ⨆ u, x.piece (g.e u)
  unit := g.pure g.T.one
  inv x := x.mix (fun i => g.invert (g.decode i))
  mul x y := x.mix (fun i => y.mix (fun j => g.product (g.decode i) (g.decode j)))

def central (x : Val B a) : B := ⨆ u : g.T.center, x.piece (g.e u)

def At (U : Ultra B) (x : Val B a) (u : g.T.X) : Prop := U.holds (x.piece (g.e u))

abbrev σ (U : Ultra B) := bits g.A U

variable {g} {U : Ultra B} {x y z : Val B a} {u v : g.T.X} {p b : B}

theorem At.mem (hx : g.At U x u) : U.holds (g.group.carrier x) :=
  U.up (le_iSup _ u) hx

theorem At.cent (hx : g.At U x u) (hu : u ∈ g.T.center) : U.holds (g.central x) :=
  U.up (le_iSup_of_le (⟨u,hu⟩ : g.T.center) le_rfl) hx

theorem At.congr (hx : g.At U x u) (h : U.holds (x.agree y)) : g.At U y u := by
  unfold At at *
  rw [← Test.atom_at] at hx ⊢
  exact U.up (Test.trans (inf_le_left.trans (x.agree_symm y).le) inf_le_right) (U.meet h hx)

theorem At.same (hx : g.At U x u) (hy : g.At U y u) : U.holds (x.agree y) :=
  U.up (le_iSup_of_le (g.e u) le_rfl) (U.meet hx hy)

theorem At.iff (hx : g.At U x u) (hy : g.At U y v) :
    U.holds (x.agree y) ↔ u = v := by
  constructor
  · intro h
    by_contra hn
    exact U.bot (U.up (y.apart (g.e.injective.ne hn)).le_bot (U.meet (hx.congr h) hy))
  · rintro rfl
    exact hx.same hy

theorem At.inv (hx : g.At U x u) : g.At U (g.group.inv x) (g.T.inv (g.σ U) u) := by
  have he := x.mix_at (fun i => g.invert (g.decode i)) (g.e u)
  rw [decode_e] at he
  have hi : g.At U (g.invert u) (g.T.inv (g.σ U) u) :=
    sample_at g.A _ (fun τ => g.e (g.T.inv τ u))
      (fun _ _ h => congrArg g.e ((g.T.inv_dep u).choose_spec _ _ h)) U
  exact hi.congr (U.up (he.trans_eq (Index.agree_symm _ _)) hx)

theorem At.mul (hx : g.At U x u) (hy : g.At U y v) :
    g.At U (g.group.mul x y) (g.T.mul (g.σ U) u v) := by
  have he := x.mix_at (fun i => y.mix (fun j => g.product (g.decode i) (g.decode j))) (g.e u)
  have hf := y.mix_at (fun j => g.product u (g.decode j)) (g.e v)
  simp only [decode_e] at he hf
  have ht : g.At U (g.product u v) (g.T.mul (g.σ U) u v) :=
    sample_at g.A _ (fun τ => g.e (g.T.mul τ u v))
      (fun _ _ h => congrArg g.e ((g.T.mul_dep u v).choose_spec _ _ h)) U
  exact (ht.congr (U.up (hf.trans_eq (Index.agree_symm _ _)) hy)).congr
    (U.up (he.trans_eq (Index.agree_symm _ _)) hx)

variable (g)

theorem pure_at (U : Ultra B) (u : g.T.X) : g.At U (g.pure u) u := by
  unfold At pure
  rw [← Test.atom_at,Index.agree_self]
  exact U.top

theorem pure_mem (p : B) (u : g.T.X) : g.group.has p (g.pure u) :=
  check fun U _ => (g.pure_at U u).mem

theorem unit_at (U : Ultra B) : g.At U g.group.unit g.T.one := g.pure_at U g.T.one

theorem localize (hx : g.group.has p x) (h : ∀ u : g.T.X, p ⊓ x.piece (g.e u) ≤ b) :
    p ≤ b := by
  apply (le_inf le_rfl hx).trans
  change p ⊓ (⨆ u, x.piece (g.e u)) ≤ b
  rw [inf_iSup_eq]
  exact iSup_le h

theorem check1 (hx : g.group.has p x)
    (h : ∀ (U : Ultra B) (u : g.T.X), U.holds p → g.At U x u → U.holds b) : p ≤ b :=
  g.localize hx (fun u => check fun U ht =>
    h U u (U.up inf_le_left ht) (U.up inf_le_right ht))

theorem check2 (hx : g.group.has p x) (hy : g.group.has p y)
    (h : ∀ (U : Ultra B) (u v : g.T.X), U.holds p → g.At U x u → g.At U y v →
      U.holds b) : p ≤ b :=
  g.localize hx (fun u => g.check1 (x := y) (inf_le_left.trans hy) fun U v ht hv =>
    h U u v (U.up inf_le_left ht) (U.up inf_le_right ht) hv)

theorem check3 (hx : g.group.has p x) (hy : g.group.has p y) (hz : g.group.has p z)
    (h : ∀ (U : Ultra B) (u v w : g.T.X), U.holds p → g.At U x u → g.At U y v →
      g.At U z w → U.holds b) : p ≤ b :=
  g.localize hx (fun u => g.check2 (x := y) (y := z) (inf_le_left.trans hy) (inf_le_left.trans hz)
    fun U v w ht hv hw => h U u v w (U.up inf_le_left ht) (U.up inf_le_right ht) hv hw)

theorem checkCent (hx : p ≤ g.central x)
    (h : ∀ (U : Ultra B) (u : g.T.X), u ∈ g.T.center → U.holds p → g.At U x u → U.holds b) :
    p ≤ b := by
  apply (le_inf le_rfl hx).trans
  rw [central,inf_iSup_eq]
  exact iSup_le fun u => check fun U ht =>
    h U u u.property (U.up inf_le_left ht) (U.up inf_le_right ht)

theorem checkCent₂ (hx : p ≤ g.central x) (hy : p ≤ g.central y)
    (h : ∀ (U : Ultra B) (u v : g.T.X), u ∈ g.T.center → v ∈ g.T.center →
      g.At U x u → g.At U y v → U.holds b) : p ≤ b := by
  apply (le_inf le_rfl hx).trans
  rw [central,inf_iSup_eq]
  exact iSup_le fun u => g.checkCent (inf_le_left.trans hy) fun U v hv ht tv =>
    h U u v u.property hv (U.up inf_le_right ht) tv

end Model
end IU1645.GG
end

#print axioms IU1645.GG.Model.At.mul
#print axioms IU1645.GG.Model.At.inv
#print axioms IU1645.GG.Model.check3
