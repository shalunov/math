import SiteNonfixed
import SiteJumps

/-! Interpreting "greater than one" directly on actual covering families. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
universe u
namespace ClosedSites.Model
open ZFSet Set Order IUActualGroundForcing MixedBV.Ground
open scoped Classical
variable {δ : Ordinal.{u}}
open MixedBV.Ground.Relative
variable {M N D L V S T E J r s : ZFSet.{u}}


def MoreThanOne (N : ZFSet.{u}) (k : Kind) (r : ZFSet.{u}) : Prop :=
  ∀ I ∈ N, ∀ F ∈ N, Covers N k r I F → ∃ x ∈ I, ∃ y ∈ I, x ≠ y

theorem plural {k : Kind} (m : Minimum N k r s) (next : Next N r s)
    (sing : Singular N r) : MoreThanOne N k r := by
  intro I hi F hf cov
  obtain ⟨f,_,inj⟩ := m.2 I hi F hf cov
  obtain ⟨d,hd,_⟩ := sing.2
  obtain ⟨x,rx,_⟩ := inj.1.2 r next.1
  obtain ⟨y,dy,_⟩ := inj.1.2 d (next.2.1.1.1 _ next.1 _ hd)
  refine ⟨x,(pair_mem_prod.mp (inj.1.1 rx)).2,y,(pair_mem_prod.mp (inj.1.1 dy)).2,?_⟩
  rintro rfl
  exact mem_irrefl _ ((inj.2 _ _ _ dy rx) ▸ hd)

theorem singleton {k : Kind} {o : ZFSet.{u}} (m : Minimum N k r o) (ho : Relative.One o) :
    ¬ MoreThanOne N k r := by
  obtain ⟨I,hi,F,hf,⟨f,_,inj,_⟩,cov⟩ := m.1
  obtain ⟨e,_,empty,step⟩ := ho
  have one (z) (hz : z ∈ o) : z = e :=
    (step.2.2 _ hz).resolve_left (fun h => empty ⟨z,h,rfl⟩)
  intro many
  obtain ⟨x,hx,y,hy,diff⟩ := many I hi F hf cov
  have image (u) (hu : u ∈ I) : pair u e ∈ f := by
    obtain ⟨z,uz,_⟩ := inj.1.2 u hu
    exact one _ (pair_mem_prod.mp (inj.1.1 uz)).2 ▸ uz
  exact diff (inj.2 _ _ _ (image x hx) (image y hy))

def spectrum (N L V : ZFSet.{u}) (δ : Ordinal.{u}) : Set (Iic δ) :=
  {i | 0 < i.val ∧ IsSuccLimit i.val ∧ MoreThanOne N .valency (initialUnion L V i.val)}

/-- Here all cardinals and all minima are those of the supplied membership model. -/
def Values (N L V J : ZFSet.{u}) (A : Set δ.ToType) : Prop :=
  initialUnion L V δ = L ∧
  ∃ o ∈ N, One o ∧ ∀ i : Iic δ, IsSuccLimit i.val →
    let r := initialUnion L V i.val
    r ∈ N ∧ Singular N r ∧
    (∃ d ∈ r, Cof N r d ∧ (d = ord i.val ∨ d ∈ ord i.val)) ∧
    ¬ Fixed N r ∧ (CofSelected J r ↔ i ∈ accumulation A) ∧
    ∃ s ∈ N, Next N r s ∧ StrongLimit N r ∧ PowerSize N r s ∧
      Minimum N .ordinary r o ∧ Minimum N .forest r o ∧
      Minimum N .bipartite r (if i ∈ accumulation A then s else o) ∧
      Minimum N .valency r (if i ∈ accumulation A then s else o) ∧
      (MoreThanOne N .valency r ↔ i ∈ accumulation A)

theorem values {a : ZFSet.{u}} {A : Set δ.ToType} (H : Row N δ L V)
    (short : AlephBound N L V a) (tab : Table N (ord δ) L V (siteSet A) T E J)
    (display : Display N (ord δ) V J) : Values N L V J A := by
  obtain ⟨o,ho,one,parts⟩ := display
  refine ⟨H.last,o,ho,one,?_⟩
  intro i lim
  have mem := H.cut_mem i.property
  obtain ⟨sing,cf⟩ := H.cut_singular i.property lim
  have nonfixed := H.not_fixed short i lim
  have selected := H.cofinal_iff tab i lim
  obtain ⟨s,hs,next,strong,power,ordinary,yes,no,_,forest⟩ := (parts _ mem).2 sing
  refine ⟨mem,sing,cf,nonfixed,selected,s,hs,next,strong,power,ordinary,forest nonfixed,?_⟩
  by_cases h : i ∈ accumulation A
  · rw [ite_eq_left h]
    obtain ⟨b,v⟩ := yes (Or.inr (selected.mpr h))
    exact ⟨b,v,fun _ => h,fun _ => plural v next sing⟩
  · rw [ite_eq_right h]
    obtain ⟨b,v⟩ := no (fun k => h (selected.mp (k.resolve_left nonfixed)))
    exact ⟨b,v,fun m => (singleton v one m).elim,fun k => (h k).elim⟩

theorem spectrum_eq {A : Set δ.ToType} (v : Values N L V J A) :
    spectrum N L V δ = accumulation A := by
  obtain ⟨_,o,_,_,all⟩ := v
  have eq (i : Iic δ) (lim : IsSuccLimit i.val) :
      MoreThanOne N .valency (initialUnion L V i.val) ↔ i ∈ accumulation A := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,e⟩ := all i lim
    exact e
  ext i
  constructor
  · rintro ⟨_,hl,k⟩
    exact (eq i hl).mp k
  · intro h
    have hl : IsSuccLimit i.val := Reaches.limit h
    exact ⟨hl.pos,hl,(eq i hl).mpr h⟩

end ClosedSites.Model
end
