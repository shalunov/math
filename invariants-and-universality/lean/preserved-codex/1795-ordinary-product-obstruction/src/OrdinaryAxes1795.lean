import StreamAssignment1795

/-! Recover the extra domain facts from the very arities used in the
donor's Minimum.faces. In particular the positional keys are internal
and distinct. No array is supplied or postulated. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V : SetObj.{u}}
variable {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}} {p q : A → Prop}
variable {O K Rl : S.{u}}
variable {h a b t s i j w r : A → S.{u}} 
variable {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}
  {J F W table : S.{u}} {L : List S.{u}}

variable {P : Type u} [Preorder P] {e : Presentation P B} {H : FilterOn M P}

theorem domainsIn (u : V.Equiv (extension H)) (t : Evaluation e H κ θ)
    (d : Domains G κ X) (r : Reflection e H X κ)
    (a : Exact (extension H) θ (view e H X κ)) :
    DomainsIn V θ (view e H X κ) := by
  obtain ⟨G',m,l⟩ := t.witness
  have inside {j : Name B} (hj : Own M j) : eval e H j ∈ V :=
    (PSet.Mem.congr_right u).mpr ((t.range _).mpr ⟨_,hj,.refl _⟩)
  have p : axisSet M I ∈ V := by
    unfold axisSet
    rw [← eval_check e H]
    exact inside d.frame.index.named
  refine ⟨exact_transport u a,p,?_,PSet.subset_iff.mp (minimumOld t u) r.oldSites,
    PSet.subset_iff.mp (minimumOld t u) r.oldFaces,inside d.frame.inputOwn,inside d.frame.decoderOwn,
    inside d.tableOwn,inside d.labelOwn,inside (d.frame.laws.pow _ d.frame.decoderOwn).1⟩
  intro i j eq
  unfold IU1794.Extension.Internal.Ordinary.key at eq
  rw [← eval_check e H,← eval_check e H] at eq
  have s := (eqRef (l.toChart.names (d.frame.index.key i (d.frame.all i)))
    (l.toChart.names (d.frame.index.key j (d.frame.all j)))).mpr eq
  unfold Same keyName at s
  rw [check_beq] at s
  by_contra bad
  exact G'.bot (G'.mono (ite_eq_right (fun h => bad (Raw.label_inj _ _ h))).le s)
where
  minimumOld (v : Evaluation e H κ θ) (w : V.Equiv (extension H)) : base M ⊆ V :=
    PSet.subset_iff.mpr fun _ h => (PSet.Mem.congr_right w).mpr (PSet.subset_iff.mp v.groundSubset h)

def AllAxes (M : Hull.{u}) (V : S.{u}) (κ θ : Cardinal.{u}) (Rl : S.{u}) :=
  ∀ n : ℕ, 2 ≤ n → ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I)
    (X : I → Type u) (v : View M X κ), Fintype.card I = n ∧ Ground X κ θ ∧
      (∀ i, axisSet M (X i) ∈ base M) ∧ v.reals = Rl ∧ DomainsIn V θ v

theorem allAxes (u : V.Equiv (extension H)) (t : Evaluation e H κ θ)
    (h : IU1794.Extension.Internal.Ordinary.Result e H κ θ) :
    AllAxes M V κ θ (eval e H (Cantor B)) := by
  intro n hn
  obtain ⟨I,hi,hnt,X,he,hx,r,⟨G,d⟩,b⟩ := h.arities n hn
  exact ⟨I,hi,hnt,X,view e H X κ,he,hx.ground,r.oldAxes,rfl,domainsIn u t d r b⟩

def orderKeys (M : Hull.{u}) {n : ℕ} (p : Fin n ≃ I) :=
  List.ofFn fun i => key M (p i)

theorem keyOrder {n : ℕ} (p : Fin n ≃ I) (d : DomainsIn V θ v) :
    (orderKeys M p).length = n ∧
    ∀ z, z ∈ axisSet M I ↔ ∃ y ∈ orderKeys M p, z.Equiv y := by
  refine ⟨List.length_ofFn,fun z => ?_⟩
  rw [d.exact.positions]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨j,rfl⟩ := p.surjective i
    exact ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,h⟩
  · rintro ⟨y,hy,h⟩
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
    exact ⟨p j,h⟩

theorem orderIn {n : ℕ} (p : Fin n ≃ I) (d : DomainsIn V θ v) (c : Frame V m) :
    ∀ z ∈ orderKeys M p, z ∈ V := fun z hz =>
  c.down d.positions (((keyOrder p d).2 z).mpr ⟨z,hz,.refl _⟩)

end IU1795.Ordinary
end
