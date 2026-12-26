import WorldIndices1794

/-! Every actual function graph in the transitive interpretation gives
a single named decoder bank. Evaluation works simultaneously at all
indices and all label inputs, with the actual output bits. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

variable [Nontrivial I] {X : I → Type u} {τ : Ordinal.{u}}

def FaceClosed (M : Hull.{u}) (X : I → Type u) :=
  ∀ a : TaggedFace X, Has M a → ∀ j, Has M (a.2 j)

omit [Nontrivial I] in
theorem face_closed [Fintype I] (X : I → Type u) : ∀ᶠ M in club, FaceClosed M X := by
  classical
  apply diagonalS
  intro a
  exact each (fun M j => Has M (a.2 j)) (fun j => has (a.2 j))

namespace Domains
variable (d : Domains G κ X) (s : Indexing G I κ τ)

theorem face_exact (c : FaceClosed M X) :
    ∃ e : TaggedFace (Axes X M) ≃ {z : World G // Belongs z d.faces},
      ∀ a, (e a).val = value G _ (d.face.key _ (d.closed.face a)) := by
  obtain ⟨g,hg⟩ := d.face.identify
  let f (a : TaggedFace (Axes X M)) : Trace M (TaggedFace X) :=
    ⟨forgetFace X a,d.closed.face a⟩
  have hi : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have e := Sigma.mk.inj (congrArg Subtype.val h)
    change i = j ∧ _ at e
    obtain ⟨rfl,he⟩ := e
    have eq : (fun k => (x k).val) = (fun k => (y k).val) := eq_of_heq he
    exact congrArg (Sigma.mk i) (funext fun k => Subtype.ext (congrFun eq k))
  have hs : Function.Surjective f := by
    rintro ⟨⟨i,a⟩,h⟩
    exact ⟨⟨i,fun j => ⟨a j,c _ h j⟩⟩,rfl⟩
  exact ⟨(Equiv.ofBijective f ⟨hi,hs⟩).trans g,fun a => hg _⟩

def inputPoint (t : I → Trace M (Color κ)) : World G :=
  value G _ (d.frame.index.code _ (d.frame.sound.inputs t)).1

theorem all_inputs [Fintype I] (x : World G) :
    Belongs x d.args ↔ ∃ t : I → Trace M (Color κ), x = d.inputPoint t := by
  constructor
  · refine Quotient.inductionOn x ?_
    rintro ⟨u,hu⟩ h
    obtain ⟨t,e⟩ := d.frame.input_full hu h
    exact ⟨_,value_eq.mpr e⟩
  · rintro ⟨t,rfl⟩
    exact d.frame.input_mem t

def bitSet (w : WellFounded (@Belongs B _ M G)) (r : Roster G ℵ₀)
    (z : SetObj.{u}) : RealSet M :=
  {i | collapse w (value G _ (r.1 i.val i.property)) ∈ z}

def Realizes (w : WellFounded (@Belongs B _ M G)) (r : Roster G ℵ₀)
    (W : SetObj.{u}) (L : Name B) :=
  Reads G (slots τ) L ∧
  (∀ i : τ.ToType, Has M i → Decoder G I κ (Raw.read L (key i))) ∧
  ∀ j : Trace M τ.ToType, ∀ t : I → Trace M (Color κ),
    ∃ D ∈ collapse w d.rules, ∃ y ∈ collapse w d.reals,
      pairSet (collapse w (slotAt s j)) D ∈ W ∧
      pairSet (collapse w (d.inputPoint t)) y ∈ D ∧
      evaluate G (Raw.read L (key j.val)) t = bitSet w r y

theorem realize (w : WellFounded (@Belongs B _ M G)) (r : Roster G ℵ₀)
    (k : Kuratowski G d.frame.laws.pairs) (W : SetObj.{u}) (hw : W ∈ universeSet w)
    (hf : SetFunction (collapse w (indexSet s)) (collapse w d.rules) W) :
    ∃ L : Name B, ∃ ho : Own M L, In G L (banks B I κ τ) ∧
      W.Equiv (collapse w (value G _ ho)) ∧ d.Realizes s w r W L := by
  have he := d.frame.ext
  have hm := (collapse_space w he k (d.lists_spec s) _ hw).mpr hf
  obtain ⟨u,hu,eq⟩ := (collapse_mem w _ _).mp hm
  induction u using Quotient.inductionOn with
  | _ l =>
    have h := d.frame.bank_read s l.property hu
    refine ⟨_,l.property,hu,eq,h.1,h.2,fun j t => ?_⟩
    obtain ⟨D,y,hD,hy,hd,hc,h₁,h₂,e⟩ := d.frame.bank_value s l.property hu j.property t
    let dv := value G _ hD
    let yv := value G _ hy
    refine ⟨collapse w dv,(collapse_belongs w he _ _).mpr hd,collapse w yv,
      (collapse_belongs w he _ _).mpr hc,(PSet.Mem.congr_right eq).mpr
        ((collapse_edge w he k _ _ _).mpr h₁),(collapse_edge w he k _ _ _).mpr h₂,?_⟩
    rw [e]
    exact Set.ext fun i => (collapse_belongs w he (value G _ (r.1 i.val i.property)) yv).symm

end Domains

end IU1794.Extension.Internal
end
