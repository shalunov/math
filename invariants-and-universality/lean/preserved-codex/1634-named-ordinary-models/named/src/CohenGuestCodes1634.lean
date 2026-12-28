import GuestAntichains1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P R : InternalForcing M} {G : Set R.Conditions}
  {I K σ Z F X r e : ZFSet.{u}} {holds : ZFSet.{u} → Prop}

/-- A row of ordinal symbols. Each nonblank symbol identifies both a
second-stage condition and an output. The symbols lie in the first extension. -/
def ReadSymbol (K X r e : ZFSet.{u}) (holds : ZFSet.{u} → Prop) (u y : ZFSet.{u}) :=
  ∃ a ∈ K, pair u (pair a y) ∈ e ∧ Accepted X r holds a

def StreamTable (I K Y H : ZFSet.{u}) (test : ZFSet.{u} → ZFSet.{u} → Prop) :=
  IsFunc (prod I omega) K H ∧ ∀ i ∈ I, ∀ y, pair i y ∈ Y ↔
    ∃ n ∈ omega, ∃ u ∈ K, pair (pair i n) u ∈ H ∧ test u y

include B in
theorem GuestRows.stream (j : GuestRows R I K σ Z F)
    (w : TailLaw P R G X holds) (g : Generic R G) (v : Square M K)
    (im : I ∈ M) (k : Roster M K X r) (c : Roster M K (prod K K) e)
    (f : IsFunc I K (val R G σ)) :
    ∃ H ∈ extension P (restrictFilter P G),
      StreamTable I K (val R G σ) H (ReadSymbol K X r e holds) := by
  obtain ⟨L,lm,l,eq⟩ := tail_colors B w v k im j.ranked j.apart
  have em := c.mem
  have fm := j.ground
  have km := v.mem
  let T := relation Z K (fun z u => ∃ a ∈ M, ∃ y ∈ M, pair z a ∈ L ∧ pair z y ∈ F ∧
    ∃ d ∈ M, d = pair a y ∧ pair u d ∈ e)
  have tm : T ∈ M := B.rel j.ranked.1 km (by internal_def)
  obtain ⟨A,am,af,code⟩ := Ranked.pick B (v.rank km (B.idBound km)) j.ranked.1 tm (by
    intro z b
    obtain ⟨a,s,_⟩ := l.2 z b
    obtain ⟨y,t,_⟩ := j.table.2 z b
    have x := (pair_mem_prod.mp (l.1 s)).2
    have p := (pair_mem_prod.mp (j.table.1 t)).2
    obtain ⟨u,m,o⟩ := c.total _ (pair_mem_prod.mpr ⟨x,p⟩)
    exact ⟨u,m,rel_mem.mpr ⟨b,m,a,B.transitive km x,y,B.transitive km p,s,t,
      _,B.space.pairing (B.transitive km x) (B.transitive km p),rfl,o⟩⟩)
  have u := w.above.generic B.space g
  have inc := stock_in_extension P u B.axioms.basic
  obtain ⟨D,dm,rd,Y,ym,V,vm,vr,un,all⟩ :=
    active_list B u w.rows im j.apart j.ranked
  obtain ⟨blank,bk,none⟩ := c.blank
  obtain ⟨H,hm,h,read⟩ := number_rows (generic_space B.axioms u) (inc im) (inc km) (inc B.nat)
    (inc j.ranked.1) ym dm vm (inc am) af vr un all bk
  refine ⟨_,hm,h,?_⟩
  intro i b y
  rw [j.read g f i b y]
  constructor
  · rintro ⟨q,a,z,t⟩
    obtain ⟨d,s,_⟩ := af.2 _ z
    obtain ⟨_,dk,x,_,p,_,l',f',_,_,rfl,m⟩ := rel_mem.mp (code s)
    have pe := func_single j.table f' t
    subst p
    obtain ⟨act,ok⟩ := (eq i b q z x l').mpr a
    have ne : d ≠ blank := fun o => none _ (o ▸ m)
    obtain ⟨n,bn,h'⟩ := (read i b d ne).mpr ⟨_,z,(rd i b _).mpr act,s⟩
    exact ⟨n,bn,d,dk,h',x,(pair_mem_prod.mp (l.1 l')).2,m,ok⟩
  rintro ⟨n,bn,d,_,h',x,_,m,ok⟩
  have ne : d ≠ blank := fun o => none _ (o ▸ m)
  obtain ⟨z,bz,act,s⟩ := (read i b d ne).mp ⟨n,bn,h'⟩
  have ac := (rd i b z).mp act
  obtain ⟨p,_,rfl⟩ := ac.2.1
  obtain ⟨_,_,_,_,_,_,l',f',_,_,rfl,m'⟩ := rel_mem.mp (code s)
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (c.unique _ _ _ m' m)
  let q : R.Conditions := ⟨p,(pair_mem_prod.mp (j.apart.1 bz)).2⟩
  exact ⟨q,(eq i b q bz _ l').mp ⟨ac,ok⟩,bz,f'⟩

include B in
theorem lift_stream (w : TailLaw P R G X holds) (g : Generic R G)
    (v : Square M K) (i : AtMost M K I) (ch : Chain R K)
    (k : Roster M K X r) (c : Roster M K (prod K K) e)
    {Y} (y : Y ∈ extension R G) (f : IsFunc I K Y) :
    ∃ H ∈ extension P (restrictFilter P G),
      StreamTable I K Y H (ReadSymbol K X r e holds) := by
  obtain ⟨σ,sm,sn,rfl⟩ := (mem_extension R G _).mp y
  obtain ⟨T,m⟩ := matrix_exists B R i.1 v.mem sm
  have a : Reading R I K σ T := ⟨m,sm,sn,i.1,v.mem⟩
  obtain ⟨_,_,d⟩ := a.guest_rows B v i.2 ch
  exact d.stream B w g v i.1 k c f

end IU1634.Internal
