import ExactScale
import ExactInverse
import ExactForcing

/-! Work on the owner's actual ground subsets, tables and native data,
including when the owner obtains its witnesses by a different choice. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
universe u
namespace ClosedSites.Shared
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Model
open scoped Classical
variable {M D L V S T E J a b i j k r x y z f g X Y : ZFSet.{u}} {δ : Ordinal.{u}}
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open Ordinal Order
local notation "Ω" => ord ω
variable {α β : Ordinal.{u}} {C : Set (Set.Iic δ)}

variable {J₀ : ZFSet.{u}}

abbrev Input (M D : ZFSet.{u}) := {S : ZFSet.{u} // S ∈ M ∧ S ⊆ D}

def decode (S : Input M (ord δ)) : Set δ.ToType :=
  {j | ord (position j) ∈ S.val}

theorem exact_sites (S : Input M (ord δ)) : siteSet (decode S) = S.val :=
  every_subset S.property.2

def from_ladders (W : Space M) (hd : ord δ ∈ M) (F : System C) (m : bundle F ∈ M) :
    Input M (ord δ) :=
  ⟨siteSet (unionSites F),inverse_mem W hd m,sites_inside _⟩

theorem decoded_union (W : Space M) (hd : ord δ ∈ M) (F : System C) (m : bundle F ∈ M) :
    decode (from_ladders W hd F m) = unionSites F :=
  Set.ext (site_decode _)

theorem unique_jump {U : ZFSet.{u}} (graph : IsFunc D L V)
    (t : JumpRow M D L V T) (u : JumpRow M D L V U) : T = U := by
  apply graph_ext t.2.1.1 u.2.1.1
  intro i hi y hy
  obtain ⟨x,ix,_⟩ := graph.2 _ hi
  have hx := (pair_mem_prod.mp (graph.1 ix)).2
  exact (t.2.2 _ hi _ hx ix y hy).trans (u.2.2 _ hi _ hx ix y hy).symm

theorem tables_equal {T' E' J' : ZFSet.{u}} (s : Scale M D L V)
    (t : Table M D L V S T E J) (t' : Table M D L V S T' E' J') :
    T = T' ∧ E = E' ∧ J = J' := by
  obtain rfl := unique_jump s.1.1 t.tau t'.tau
  exact ⟨rfl,unique_jump t.tau.2.1 t.eta t'.eta,
    ZFSet.ext fun z => (t.selected.2 z).trans (t'.selected.2 z).symm⟩

theorem native_equal {T' E' J' X' Y' : ZFSet.{u}} (d : Data M D L V T E J X Y)
    (d' : Data M D L V T' E' J' X' Y') :
    T = T' ∧ E = E' ∧ J = J' ∧ X = X' ∧ Y = Y' ∧ d.bank.forcing = d'.bank.forcing := by
  obtain ⟨rfl,rfl,rfl⟩ := tables_equal d.scale d.table d'.table
  have q : X = X' := ZFSet.ext fun z => (d.supports.2 z).trans (d'.supports.2 z).symm
  have w : Y = Y' := ZFSet.ext fun z => (d.incidences.2 z).trans (d'.incidences.2 z).symm
  subst X'
  subst Y'
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def selected (D L T S : ZFSet.{u}) :=
  ZFSet.sep (fun t => ∃ i ∈ D, i ∈ S ∧ pair i t ∈ T) L

theorem ground_table (d : Data M D L V T E J₀ X Y) (S : Input M D) :
    Table M D L V S.val T E (selected D L T S.val) := by
  obtain ⟨A,m,h⟩ := d.space.selected d.dom d.bound d.table.tau.1
    d.table.tau.2.1 S.property.1
  have eq : selected D L T S.val = A := by
    ext t
    rw [selected,ZFSet.mem_sep,h]
    refine and_iff_right_of_imp ?_
    rintro ⟨i,_,_,it⟩
    exact (pair_mem_prod.mp (d.table.tau.2.1.1 it)).2
  rw [eq]
  exact ⟨d.table.tau,d.table.eta,m,h⟩

theorem data_table (d : Data M (ord δ) L V T E J₀ X Y) (S : Input M (ord δ)) :
    Table M (ord δ) L V (siteSet (decode S)) T E (selected (ord δ) L T S.val) := by
  rw [exact_sites]
  exact ground_table d S

/-- All site parameters are check names on this very P. -/
def Old (B : GroundZF M) (P : InternalForcing M) (G : Set P.Conditions) (x : ZFSet.{u}) :=
  ∃ hx : x ∈ M, (Code.old B P hx).get G = x

theorem old {P : InternalForcing M} {G : Set P.Conditions} (B : GroundZF M)
    (gen : Generic P G) (hx : x ∈ M) : Old B P G x := ⟨hx,Code.old_get B hx gen⟩

def Parameters (B : GroundZF M) (P : InternalForcing M) (G : Set P.Conditions)
    (D L a b V S T E J : ZFSet.{u}) : Prop :=
  Old B P G D ∧ Old B P G L ∧ Old B P G a ∧ Old B P G b ∧
    Old B P G V ∧ Old B P G S ∧ Old B P G T ∧ Old B P G E ∧ Old B P G J ∧
    ∀ i ∈ D, ∃ n t e, Labels L V T E i n t e ∧ D ∈ n ∧ Regular M n ∧
      Next M n t ∧ Next M t e ∧ Old B P G i ∧ Old B P G n ∧ Old B P G t ∧ Old B P G e ∧
      (t ∈ J ↔ i ∈ S)

theorem names_read {P : InternalForcing M} {G : Set P.Conditions} (B : GroundZF M)
    (gen : Generic P G) (d : Data M D L V T E J₀ X Y) (ix : IndexData M L a b)
    (S : Input M D) :
    Parameters B P G D L a b V S.val T E (selected D L T S.val) := by
  have tab := ground_table d S
  have o := d.ordinal
  refine ⟨old B gen d.dom,old B gen d.bound,old B gen (d.space.down d.bound ix.1),
    old B gen (d.space.down d.bound ix.2.1),old B gen d.values,old B gen S.property.1,
    old B gen tab.tau.1,old B gen tab.eta.1,old B gen tab.selected.1,?_⟩
  intro i hi
  obtain ⟨n,t,e,l⟩ := d.labels hi
  obtain ⟨dn,reg,nt,te⟩ := d.true_labels hi l
  refine ⟨n,t,e,l,dn,reg,nt,te,old B gen (d.space.down d.dom hi),
    old B gen (d.space.down d.bound l.1),old B gen (d.space.down d.bound l.2.1),
    old B gen (d.space.down d.bound l.2.2.1),?_⟩
  rw [tab.selected.2]
  refine ⟨?_,fun h => ⟨i,hi,h,l.2.2.2.2.1⟩⟩
  rintro ⟨j,hj,sj,jt⟩
  obtain ⟨m,_,_,q⟩ := d.labels hj
  obtain ⟨_,_,mt,_⟩ := d.true_labels hj q
  have eq := (tab.tau.2.1.2 _ hj).unique q.2.2.2.2.1 jt
  rw [eq] at mt
  have od := (o.sub l.1).sub dn
  rcases od.2.2 i hi j hj with lt|rfl|gt
  · obtain ⟨z,zm,_,_,nz,_⟩ :=
      (d.scale.2 _ hj _ q.1 q.2.2.2.1).1 _ lt _ l.1 l.2.2.2.1
    have tz : t = z := (tab.tau.2.1.2 _ hi).unique l.2.2.2.2.1
      ((tab.tau.2.2 _ hi _ l.1 l.2.2.2.1 _ (o.1 _ q.1 _ zm)).mpr nz)
    exact (mem_asymm (tz.symm ▸ zm) mt.1).elim
  · exact sj
  obtain ⟨z,zn,_,_,mz,_⟩ :=
    (d.scale.2 _ hi _ l.1 l.2.2.2.1).1 _ gt _ q.1 q.2.2.2.1
  have tz : t = z := (tab.tau.2.1.2 _ hj).unique jt
    ((tab.tau.2.2 _ hj _ q.1 q.2.2.2.1 _ (o.1 _ l.1 _ zn)).mpr mz)
  exact (mem_asymm (tz.symm ▸ zn) nt.1).elim

end ClosedSites.Shared
end
