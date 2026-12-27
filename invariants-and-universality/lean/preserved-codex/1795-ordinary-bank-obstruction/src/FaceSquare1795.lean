import CanonicalSites1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}
variable {n S₀ F₀ f g a b i j : S.{u}} {k : ℕ} {p : Fin k ≃ I}

variable {cols : Columns V M X Θ} {x₀ y₀ : Tuple (Axes X M)} {t u : S.{u}}

theorem extendFace (s : Slots V M X) (d : DomainsIn V θ v)
    (ht : t ∈ axisSet M (TaggedFace X)) :
    ∃ (x : Tuple (Axes X M)) (i : I), t.Equiv (slot X M x i) := by
  classical
  obtain ⟨⟨i,z⟩,e⟩ := (d.exact.faces t).mp ht
  obtain ⟨y⟩ := s.seed
  let x : Tuple (Axes X M) := fun j => if h : j = i then y j else z ⟨j,h⟩
  have eq : dropFace (Axes X M) i x = z := by
    funext j
    exact dite_eq_right j.property
  have w : tag (Axes X M) x i = ⟨i,z⟩ := congrArg (Sigma.mk i) eq
  rw [← w] at e
  exact ⟨x,i,e⟩

theorem slotEq (s : Slots V M X) {i j : I} :
    (slot X M x₀ i).Equiv (slot X M y₀ j) ↔
      i = j ∧ ∀ l, l ≠ i → x₀ l = y₀ l := by
  constructor
  · intro h
    have q : tag X (forget X x₀) i = tag X (forget X y₀) j :=
      s.faces _ _ (s.face (tag (Axes X M) x₀ i)) (s.face (tag (Axes X M) y₀ j)) h
    have eq : i = j := congrArg Sigma.fst q
    subst j
    have r : dropFace X i (forget X x₀) = dropFace X i (forget X y₀) :=
      eq_of_heq (Sigma.mk.inj q).2
    exact ⟨rfl,fun l hl => Subtype.ext (congrFun r ⟨l,hl⟩)⟩
  rintro ⟨rfl,h⟩
  have r : dropFace X i (forget X x₀) = dropFace X i (forget X y₀) :=
    funext fun l => congrArg Subtype.val (h l.val l.property)
  unfold slot tag
  rw [r]

theorem pointMem (d : DomainsIn V θ v) (x : Tuple (Axes X M)) :
    siteKey X M x ∈ axisSet M (sites X) := (d.exact.points _).mpr ⟨x,.refl _⟩

def Across (X : I → Type u) (M : Hull.{u}) (V n Θ S₀ f : S.{u}) (N : Clock O)
    (p : Fin k ≃ I) (x : Tuple (Axes X M)) (i : I) (t : S.{u}) :=
  ∃ a ∈ S₀, pairSet (siteKey X M x) a ∈ f ∧ Deletion V n Θ a (pos N p i) t

/-- Comparison in both directions. A different filling of the omitted
coordinate gives the same image, and only that coordinate may differ. -/
theorem squareEq (c : Frame V m) (down : ∀ n ∈ O, Normalize.sub n O)
    (e : n.Equiv (N.tick k)) (d : DomainsIn V θ v) (s : Slots V M X)
    (sl : Slice V n Θ S₀ F₀) (m₀ : SiteMap cols N p S₀ f)
    {i j : I} (ht : t ∈ F₀) (hu : u ∈ F₀)
    (r : Across X M V n Θ S₀ f N p x₀ i t) (w : Across X M V n Θ S₀ f N p y₀ j u) :
    t.Equiv u ↔ (slot X M x₀ i).Equiv (slot X M y₀ j) := by
  obtain ⟨a,ha,fa,del⟩ := r
  obtain ⟨b,hb,fb,del'⟩ := w
  rw [slotEq s]
  by_cases eq : i = j
  · subst j
    have g := (m₀.graph.2 _ (pointMem d x₀) _ ha).mp fa
    have h := (m₀.graph.2 _ (pointMem d y₀) _ hb).mp fb
    have co := spellCoord ((sl.site _ (c.down sl.sites ha)).mp ha)
      ((sl.site _ (c.down sl.sites hb)).mp hb) g h
    rw [sameDeletion ((sl.face _).mp ht) ((sl.face _).mp hu) del del',and_iff_right rfl]
    constructor
    · exact fun q l hl => (co l).mp (q _ (posIn p e l) (fun z => hl (posEq z)))
    intro q l hl z y hy
    obtain ⟨j,u⟩ := posEnum down e p hl
    have ne : j ≠ i := by rintro rfl; exact z u
    rw [shift u,shift (f := b) u]
    exact (co j).mpr (q j ne) y hy
  obtain ⟨_,_,v₁,_⟩ := del
  obtain ⟨_,_,v₂,_⟩ := del'
  exact iff_of_false (fun h => eq (posEq (groundPair_inj
    (v₁.symm.trans (h.trans v₂))).1)) (fun h => eq h.1)

end IU1795.Ordinary.Transport
end
