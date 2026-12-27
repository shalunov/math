import MissFormula1795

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

variable {n S₀ F₀ T W Z : S.{u}}

theorem sliceUnique (c : Frame V m) (ha : S₀ ∈ V) (hb : F₀ ∈ V)
    (g : SliceSpec V n Θ S₀ F₀) (q : Slice V n Θ W Z) : S₀.Equiv W ∧ F₀.Equiv Z := by
  constructor
  · apply PSet.Mem.ext
    intro x
    exact ⟨fun h => let u := c.down ha h
                    (q.site x u).mpr ((g.1 x u).mp h),
      fun h => let u := c.down q.sites h
               (g.1 x u).mpr ((q.site x u).mp h)⟩
  apply PSet.Mem.ext
  intro y
  exact ⟨fun h => (q.face y).mpr ((g.2 y (c.down hb h)).mp h),
    fun h => (g.2 y (c.down q.faces h)).mpr ((q.face y).mp h)⟩

theorem omitsIff (c : Frame V m) (sl : Slice V n Θ S₀ F₀) :
    Omits H C N Θ J n T ↔ Missed H C N n Θ S₀ F₀ J T := by
  refine ⟨?_,fun p => ⟨_,sl.sites,_,sl.faces,⟨sl.site,fun _ _ => sl.face _⟩,p⟩⟩
  rintro ⟨_,ha,_,hb,g,u⟩
  obtain ⟨s,t⟩ := sliceUnique c ha hb g sl
  simpa only [Missed,Runs,Linked,SetFunction,PSet.Mem.congr_right s,
    PSet.Mem.congr_right t] using u

def Large (N : Clock O) (n : S.{u}) := n ∈ O ∧ N.tick 1 ∈ n

structure Candidates (H : Hosts V) (C : Coding V O K Rl) (N : Clock O)
    (Θ J I Z r : S.{u}) : Prop where
  indices : I ∈ V
  arities : ∀ n, n ∈ I ↔ Large N n
  tables : Z ∈ V
  inside : r ∈ V
  rows : Members I Z r (Omits H C N Θ J)
  read : ∀ n T, pairSet n T ∈ r ↔ Large N n ∧ T ∈ V ∧ Omits H C N Θ J n T

theorem candidates (c : Frame V m) (D₀ : DomainsOn V O Θ K)
    (down : ∀ n ∈ O, Normalize.sub n O) (ht : Θ ∈ V) (hj : J ∈ V)
    (H : Hosts V) (C : Coding V O K Rl) (N : Clock O) :
    ∃ I Z r, Candidates H C N Θ J I Z r := by
  obtain ⟨I,hi,idx⟩ := separate c C.omega (fun n => N.tick 1 ∈ n)
    ((con c (c.down C.omega (N.mem 1))).mem (var c))
  obtain ⟨P,hp,prod⟩ := c.prod D₀.siteBox.graphsIn C.reals
  obtain ⟨Z,hz,pow⟩ := c.power hp
  obtain ⟨r,hr,q⟩ := Relation.collect (omitsD H C N c ht hj) hi hz
  refine ⟨I,Z,r,hi,idx,hz,hr,q,?_⟩
  intro n T
  rw [memberPair q,idx]
  refine ⟨fun h => ⟨h.1,c.down hz h.2.1,h.2.2⟩,fun h => ⟨h.1,?_,h.2.2⟩⟩
  obtain ⟨S₀,F₀,sl,_⟩ := slices c D₀ C.omega down h.1.1
  have a := ((omitsIff c sl).mp h.2.2).1
  have sub : Normalize.sub S₀ D₀.siteBox.allGraphs := by
    intro x hx
    have xv := c.down sl.sites hx
    exact D₀.siteBox.contains (down _ h.1.1) xv ((sl.site x xv).mp hx)
  exact (pow _ h.2.1).mpr (graphBound a sub (fun _ u => u) prod)

end IU1795.Ordinary.Transport
end
