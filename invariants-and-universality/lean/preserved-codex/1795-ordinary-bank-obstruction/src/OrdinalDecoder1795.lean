import FaceInjection1795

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

variable {n r h a y₀ : S.{u}} {k : ℕ}

def IdGraph (n r : S.{u}) := Graph n n r (fun x y => x.Equiv y)
def tickList (N : Clock O) (k : ℕ) := List.ofFn (fun i : Fin k => N.tick i.val)

theorem identityGraph (c : Frame V m) (hn : n ∈ V) : ∃ r ∈ V, IdGraph n r := by
  have d : Relation c (fun x y => x.Equiv y) := fun x y => x.eq y
  exact d.graph hn hn (fun i hi => ⟨⟨i,hi,.refl _⟩,fun _ _ _ _ a b => a.symm.trans b⟩)

theorem identityChart (e : n.Equiv (N.tick k)) (hr : r ∈ V) (d : IdGraph n r) :
    Positions V N n n r (tickList N k) := by
  refine ⟨by simpa only [tickList,List.length_ofFn] using e,hr,⟨⟨d.1,?_⟩,?_⟩,?_⟩
  · intro z hz x hx y hy a b
    exact ((d.2 x hx z hz).mp a).trans ((d.2 y hy z hz).mp b).symm
  · exact fun z hz => ⟨z,hz,(d.2 _ hz _ hz).mpr (.refl _)⟩
  intro i hi
  have h := (PSet.Mem.congr_right e).mpr ((N.lt i k).mpr
    (by simpa only [tickList,List.length_ofFn] using hi))
  simp only [tickList,List.getElem_ofFn]
  exact (d.2 _ h _ h).mpr (.refl _)

def Output (H : Hosts V) (C : Coding V O K Rl) (N : Clock O) (n h a y : S.{u}) :=
  ∃ r ∈ V, IdGraph n r ∧ RawOutput H C N n n r h a y

theorem outputD {v : A → S.{u}} (H : Hosts V) (C : Coding V O K Rl) (N : Clock O)
    (n : T c R x) (h : T c R y) (a : T c R z) (t : T c R v) :
    D c R (fun w => Output H C N (x w) (y w) (z w) (v w)) :=
  (((functionD n.wk n.wk (var c)).and (n.wk.all (n.wk.wk.all
    (((var c).wk.wk.edge (var c).wk (var c)).bi ((var c).wk.eq (var c)))))).and
      (rawOutputD H C N n.wk n.wk (var c) h.wk a.wk t.wk)).existsV

theorem ordinalOutput (c : Frame V m) (down : ∀ n ∈ O, Normalize.sub n O)
    (e : n.Equiv (N.tick k)) (hh : h ∈ V) (ha : a ∈ V) (fn : SetFunction n K a) :
    Output H C N n h a y₀ ↔ H.output C (tickList N k) h a y₀ := by
  have hn := c.down C.omega ((PSet.Mem.congr_left e).mpr (N.mem _))
  have same {r} (hr : r ∈ V) (d : IdGraph n r) :
      RawOutput H C N n n r h a y₀ ↔ H.output C (tickList N k) h a y₀ := by
    apply rawOutputIff c down (identityChart e hr d) hn hh ha fn fn
    exact fun _ hi _ hj g _ _ => shift ((d.2 _ hi _ hj).mp g).symm
  constructor
  · exact fun ⟨_,hr,d,u⟩ => (same hr d).mp u
  obtain ⟨r,hr,d⟩ := identityGraph c hn
  exact fun u => ⟨r,hr,d,(same hr d).mpr u⟩

end IU1795.Ordinary.Transport
end
