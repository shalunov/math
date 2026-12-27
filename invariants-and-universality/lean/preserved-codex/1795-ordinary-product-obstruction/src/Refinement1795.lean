import Entourages1795

/-! Build the refining chain, prove that the classes coincide on
equivalent representatives and verify multiplication compatibility. -/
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
namespace Hosts
variable (H : Hosts V) (C : Coding V O K Rl)
  {L : List S.{u}} {host arg key seq token argSlot time value : S.{u}}

variable {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] {e : S.{u}}

def fine (O K h e s : S.{u}) :=
  ∀ i ∈ O, ∃ a ∈ K, pairSet i a ∈ s ∧ H.basic h a e ∧
    ∃ j ∈ O, ∃ b ∈ K, pairSet j b ∈ s ∧ H.shrink h a b ∧ H.uniformMul h a b

theorem refining (c : Frame V m) (N : Clock O) (ord : PresentedOrdinal K ι)
    (hh : host ∈ V) (he : e ∈ V) (hk : key ∈ K) (hb : H.basic host key e)
    (u : H.uniform K host e) :
    ∃ s ∈ C.streams, pairSet (N.tick 0) key ∈ s ∧ H.fine O K host e s := by
  have total (a) (ha : a ∈ K) : ∃ b ∈ K, H.step host e a b := by
    by_cases p : H.basic host a e
    · obtain ⟨b,q,g⟩ := u a ha p
      exact ⟨b,q,fun _ => g⟩
    exact ⟨a,ha,fun r => (p r).elim⟩
  obtain ⟨f,hf,g,d⟩ := leastGraph c C.kappa ord C.kappa (H.stepD c hh he) total
  let A := {a : S.{u} // a ∈ K}
  have successor (a : A) : ∃ b : A, pairSet a.val b.val ∈ f := by
    obtain ⟨b,hb,p⟩ := (g.2 _ a.property).1
    exact ⟨⟨_,hb⟩,p⟩
  choose φ hφ using successor
  let t : ℕ → A := Nat.rec ⟨key,hk⟩ (fun _ a => φ a)
  have path (i) : pairSet (t i).val (t (i+1)).val ∈ f := hφ (t i)
  have advance (i) : H.step host e (t i).val (t (i+1)).val :=
    ((d _ (t i).property _ (t (i+1)).property).mp (path i)).1
  have basicAt (i) : H.basic host (t i).val e := by
    induction i with
    | zero => exact hb
    | succ n ih => exact (advance n ih).1
  obtain ⟨s,hs,hs'⟩ := C.orbit N c (u := fun i => (t i).val)
    (fun i => (t i).property) hf g path
  refine ⟨s,hs,hs' 0,fun i hi => ?_⟩
  obtain ⟨n,en⟩ := N.enum i hi
  exact ⟨_,(t n).property,(PSet.Mem.congr_left (pairSet_congr en (.refl _))).mpr (hs' n),
    basicAt n,_,N.mem (n+1),_,(t (n+1)).property,hs' (n+1),(advance n (basicAt n)).2⟩

theorem closeAt {x y i a : S.{u}} (f : SetFunction O K seq) (hi : i ∈ O)
    (ha : a ∈ K) (p : pairSet i a ∈ seq) (h : H.close O K host seq x y) :
    H.near host a x y := by
  obtain ⟨b,hb,g,z,hz,q,w,t⟩ := h i hi
  have eq := (f.2 _ hi).2 _ hb _ ha g p
  exact ⟨_,hz,q,(PSet.Mem.congr_left (pairSet_congr (pairSet_congr (.refl _) eq) (.refl _))).mp w,t⟩

theorem fineParallel (f : SetFunction O K seq) (h : H.fine O K host e seq) :
    H.Parallel O K host seq ∧ H.compatibleProducts O K host seq := by
  constructor
  · intro x hx px y hy py eq z hz pz
    constructor
    · intro l i hi
      obtain ⟨a,ha,p,_,j,hj,b,hb,q,r,_⟩ := h i hi
      exact ⟨a,ha,p,(r x hx px y hy py z hz pz (H.closeAt f hj hb q eq)).1
        (H.closeAt f hj hb q l)⟩
    · intro l i hi
      obtain ⟨a,ha,p,_,j,hj,b,hb,q,r,_⟩ := h i hi
      exact ⟨a,ha,p,(r x hx px y hy py z hz pz (H.closeAt f hj hb q eq)).2
        (H.closeAt f hj hb q l)⟩
  intro x hx px y hy py z hz pz x' hx' px' y' hy' py' z' hz' pz' m n u v i hi
  obtain ⟨a,ha,p,_,j,hj,b,hb,q,_,r⟩ := h i hi
  exact ⟨a,ha,p,r x hx px y hy py z hz pz x' hx' px' y' hy' py' z' hz' pz' m n
    (H.closeAt f hj hb q u) (H.closeAt f hj hb q v)⟩

end Hosts

end IU1795.Ordinary
end
