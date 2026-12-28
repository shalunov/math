import PlainOutcome1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {V z x d p q : ZFSet.{u}} {Q : InternalForcing M} (w : IsCohen M V omega Q)

def BitChange (z x d e : ZFSet.{u}) :=
  (x = z ∧ ¬ d = e) ∨ (¬ x = z ∧ d = e)

def Toggled (M z p q : ZFSet.{u}) :=
  ∀ x ∈ M, ∀ d ∈ M, pair x d ∈ q ↔
    d ∈ digits ∧ ∃ e ∈ M, pair x e ∈ p ∧ BitChange z x d e

theorem change_symm {e} (h : BitChange z x d e) : BitChange z x e d :=
  h.imp (fun k => ⟨k.1,Ne.symm k.2⟩) (fun k => ⟨k.1,k.2.symm⟩)

theorem change_unique {e f} (h : BitChange z x d e) (k : BitChange z x f e)
    (u : d ∈ digits) (t : f ∈ digits) (v : e ∈ digits) : d = f := by
  rcases h with ⟨rfl,a⟩|⟨m,rfl⟩
  · have b := (k.resolve_right (fun t => t.1 rfl)).2
    rcases mem_pair.mp u with u|u <;> rcases mem_pair.mp t with t|t <;>
      rcases mem_pair.mp v with v|v <;> grind
  exact (k.resolve_left (fun t => m t.1)).2.symm

theorem change_exists (x z : ZFSet.{u}) (u : d ∈ digits) :
    ∃ e ∈ digits, BitChange z x e d := by
  by_cases v : x = z
  · rcases mem_pair.mp u with rfl|rfl
    · exact ⟨_,one_digit,.inl ⟨v,Ne.symm zero_ne_one⟩⟩
    exact ⟨_,zero_digit,.inl ⟨v,zero_ne_one⟩⟩
  exact ⟨_,u,.inr ⟨v,rfl⟩⟩

include w in
theorem IsCohen.eq_of_entries (p q : Q.Conditions)
    (h : ∀ x d, pair x d ∈ p.val ↔ pair x d ∈ q.val) : p = q := by
  obtain ⟨_,_,f⟩ := w.typed p
  obtain ⟨_,_,g⟩ := w.typed q
  apply Subtype.ext
  apply ZFSet.ext
  intro z
  constructor
  · intro t
    obtain ⟨_,_,_,_,rfl⟩ := mem_prod.mp (f.1 t)
    exact (h _ _).mp t
  intro t
  obtain ⟨_,_,_,_,rfl⟩ := mem_prod.mp (g.1 t)
  exact (h _ _).mpr t

include B w in
theorem toggle_exists (zm : z ∈ M) (p : Q.Conditions) :
    ∃ q : Q.Conditions, Toggled M z p.val q.val := by
  obtain ⟨m,D,dm,s,k,f⟩ := (w.cond _).mp p.property
  let L := relation D digits (fun x d => ∃ e ∈ M, pair x e ∈ p.val ∧ BitChange z x d e)
  have bm := B.bits
  have lm : L ∈ M := B.rel dm bm (by unfold BitChange; internal_def)
  have g : IsFunc D digits L := by
    refine ⟨fun _ t => (mem_sep.mp t).1,?_⟩
    intro x u
    obtain ⟨y,t,_⟩ := f.2 x u
    have j := (pair_mem_prod.mp (f.1 t)).2
    obtain ⟨e,a,b⟩ := change_exists x z j
    refine ⟨e,rel_mem.mpr ⟨u,a,y,B.transitive bm j,t,b⟩,?_⟩
    intro d v
    obtain ⟨_,c,_,_,s,l⟩ := rel_mem.mp v
    obtain rfl := func_single f s t
    exact change_unique l b c a j
  have q := (w.cond L).mpr ⟨lm,D,dm,s,k,g⟩
  refine ⟨⟨_,q⟩,fun x _ d _ => ⟨fun t => (rel_mem.mp t).2,?_⟩⟩
  rintro ⟨i,e,m,h,a⟩
  exact rel_mem.mpr ⟨(pair_mem_prod.mp (f.1 h)).1,i,e,m,h,a⟩


include w in
theorem toggle_unique (p q r : Q.Conditions)
    (h : Toggled M z p.val q.val) (k : Toggled M z p.val r.val) : q = r := by
  apply w.eq_of_entries
  intro x d
  have aux (s : Q.Conditions) (t : pair x d ∈ s.val) : x ∈ M ∧ d ∈ M := by
    have a := Q.down (Q.down Q.carrier_mem s.property) t
    have b := Q.down a (mem_pair.mpr (.inr rfl))
    exact ⟨Q.down b (mem_pair.mpr (.inl rfl)),Q.down b (mem_pair.mpr (.inr rfl))⟩
  exact ⟨fun e => (k _ (aux q e).1 _ (aux q e).2).mpr ((h _ (aux q e).1 _ (aux q e).2).mp e),
    fun e => (h _ (aux r e).1 _ (aux r e).2).mpr ((k _ (aux r e).1 _ (aux r e).2).mp e)⟩

include B w in
theorem toggle_back (p q : Q.Conditions) (h : Toggled M z p.val q.val) :
    Toggled M z q.val p.val := by
  obtain ⟨_,_,f⟩ := w.typed p
  intro x xm d dm
  constructor
  · intro t
    have i := (pair_mem_prod.mp (f.1 t)).2
    obtain ⟨e,a,k⟩ := change_exists x z i
    have em := B.transitive B.bits a
    exact ⟨i,e,em,(h _ xm _ em).mpr ⟨a,d,dm,t,k⟩,change_symm k⟩
  rintro ⟨u,e,em,s,k⟩
  obtain ⟨a,r,_,t,l⟩ := (h _ xm _ em).mp s
  have eq := change_unique k (change_symm l) u (pair_mem_prod.mp (f.1 t)).2 a
  exact eq.symm ▸ t

include B w in
theorem toggle_mono (V' : V ∈ M) (p p' q q' : Q.Conditions)
    (h : Toggled M z p.val q.val) (k : Toggled M z p'.val q'.val)
    (l : Q.le p p') : Q.le q q' := by
  obtain ⟨_,s,f⟩ := w.typed q'
  apply (w.order _ _).mpr
  intro t a
  obtain ⟨x,i,d,b,rfl⟩ := mem_prod.mp (f.1 a)
  have xm := B.transitive V' (s i)
  have dm := B.transitive B.bits b
  obtain ⟨u,e,m,t,j⟩ := (k _ xm _ dm).mp a
  exact (h _ xm _ dm).mpr ⟨u,e,m,(w.order _ _).mp l t,j⟩

def Skips (q z : ZFSet.{u}) := ∀ d, pair z d ∉ q

include w in
theorem toggle_fixed (p : Q.Conditions) (s : Skips p.val z) : Toggled M z p.val p.val := by
  obtain ⟨_,_,f⟩ := w.typed p
  intro x _ d dm
  constructor
  · intro e
    exact ⟨(pair_mem_prod.mp (f.1 e)).2,d,dm,e,.inr ⟨fun k => s d (k ▸ e),rfl⟩⟩
  rintro ⟨_,e,_,t,⟨rfl,_⟩|⟨_,rfl⟩⟩
  · exact (s _ t).elim
  exact t

end IU1634.Internal
