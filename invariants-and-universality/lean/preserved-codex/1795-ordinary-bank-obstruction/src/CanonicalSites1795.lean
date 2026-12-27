import PositionValues1795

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

variable {cols : Columns V M X Θ}

def Spells (cols : Columns V M X Θ) (N : Clock O) (p : Fin k ≃ I) (x a : S.{u}) :=
  ∀ i : I, ∃ y ∈ Θ, pairSet x y ∈ cols.col i ∧ pairSet (pos N p i) y ∈ a

theorem spellD [Fintype I] (c : Frame V m) (ho : O ∈ V) (ht : Θ ∈ V)
    (cols : Columns V M X Θ) (N : Clock O) (p : Fin k ≃ I) : Relation c (Spells cols N p) := by
  intro A R x y u w
  let q (i : I) (s : A) := ∃ a ∈ Θ, pairSet (x s) a ∈ cols.col i ∧ pairSet (pos N p i) a ∈ y s
  have d (i : I) : D c R (q i) :=
    (con c ht).some (((con c (cols.inside i)).edge u.wk (var c)).and
      (w.wk.edge (con c (c.down ho (N.mem _))) (var c)))
  exact (anyFinite (p := fun i s => ¬q i s) (fun i => (d i).neg)).neg.iff fun _ => by
    exact ⟨fun h i => of_not_not (fun u => h ⟨i,u⟩),fun h ⟨i,u⟩ => u (h i)⟩

theorem spellMaps (c : Frame V m) (ho : O ∈ V) (ht : Θ ∈ V)
    (down : ∀ n ∈ O, Normalize.sub n O) (e : n.Equiv (N.tick k))
    (sl : Slice V n Θ S₀ F₀) (cols : Columns V M X Θ) (p : Fin k ≃ I) :
    MapsTo (axisSet M (sites X)) S₀ (Spells cols N p) := by
  intro z hz
  choose val inside edge using fun i => ((cols.fn i).2 z hz).1
  obtain ⟨a,ha,fa,h⟩ := clockGraph c ho down ht e (fun i => val (p i)) (fun i => inside (p i))
  constructor
  · refine ⟨_,(sl.site _ ha).mpr fa,fun i => ⟨_,inside i,edge i,?_⟩⟩
    simpa only [Equiv.apply_symm_apply,pos] using h (p.symm i)
  intro u hu v hv su sv
  have fu := (sl.site _ (c.down sl.sites hu)).mp hu
  have fv := (sl.site _ (c.down sl.sites hv)).mp hv
  apply samePairs fu.1 fv.1
  intro j hj y hy
  obtain ⟨i,w⟩ := posEnum down e p hj
  obtain ⟨_,_,r,s⟩ := su i
  obtain ⟨_,_,t,l⟩ := sv i
  rw [shift w,shift (f := v) w]
  exact (atValues fu fv s l).mpr (unique (cols.fn i) r t) y hy

theorem spellCoord {x y : Tuple (Axes X M)} (fn : SetFunction n Θ a) (gn : SetFunction n Θ b)
    (u : Spells cols N p (siteKey X M x) a) (w : Spells cols N p (siteKey X M y) b) (i : I) :
    (∀ z ∈ Θ, pairSet (pos N p i) z ∈ a ↔ pairSet (pos N p i) z ∈ b) ↔ x i = y i := by
  obtain ⟨_,_,r,s⟩ := u i
  obtain ⟨_,_,t,l⟩ := w i
  exact (atValues fn gn s l).trans (cols.same i x y _ _ r t)

structure SiteMap (cols : Columns V M X Θ) (N : Clock O) (p : Fin k ≃ I) (S₀ f : S.{u}) : Prop where
  inside : f ∈ V
  inj : Injection (axisSet M (sites X)) S₀ f
  graph : Graph (axisSet M (sites X)) S₀ f (Spells cols N p)

theorem makeSiteMap [Fintype I] (c : Frame V m) (ho : O ∈ V) (ht : Θ ∈ V)
    (down : ∀ n ∈ O, Normalize.sub n O) (e : n.Equiv (N.tick k)) (d : DomainsIn V θ v)
    (sl : Slice V n Θ S₀ F₀) (cols : Columns V M X Θ) (p : Fin k ≃ I) :
    ∃ f, SiteMap cols N p S₀ f := by
  obtain ⟨f,hf,g⟩ := Relation.graph (spellD c ho ht cols N p) d.sites sl.sites
    (spellMaps c ho ht down e sl cols p)
  refine ⟨f,hf,⟨g.1,?_⟩,g⟩
  intro a ha z hz w hw r s
  obtain ⟨x,u⟩ := (d.exact.points z).mp hz
  obtain ⟨y,t⟩ := (d.exact.points w).mp hw
  have fa := (sl.site _ (c.down sl.sites ha)).mp ha
  have l := (g.2 _ ((PSet.Mem.congr_left u).mp hz) _ ha).mp ((shift u).mp r)
  have b := (g.2 _ ((PSet.Mem.congr_left t).mp hw) _ ha).mp ((shift t).mp s)
  have eq : x = y := funext fun i => (spellCoord fa fa l b i).mp (fun _ _ => Iff.rfl)
  subst y
  exact u.trans t.symm

end IU1795.Ordinary.Transport
end
