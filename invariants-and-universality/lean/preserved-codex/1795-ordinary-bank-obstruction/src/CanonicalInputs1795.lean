import BlockCells1795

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

variable {n S₀ F₀ A₀ Z₀ R₀ bank T t x₀ y₀ b a U₀ W W₀ E δ ν β h f F P₀ : S.{u}}
  {k : ℕ} {D₀ : DomainsOn V O Θ K}

abbrev Digit (k : ℕ) := ULift.{u} (Fin k)
def digits (k : ℕ) : List (Digit.{u} k) := List.ofFn ULift.up

def RowFaces (V : S.{u}) (N : Clock O) (k : ℕ) (Θ F₀ x : S.{u}) (l : Digit.{u} k → S.{u}) :=
  ∀ i, l i ∈ F₀ ∧ Deletion V (N.tick k) Θ x (N.tick i.down.val) (l i)

theorem rowFaces (c : Frame V m) (ho : O ∈ V) (ht : Θ ∈ V)
    (sl : Slice V (N.tick k) Θ S₀ F₀) (hx : x₀ ∈ S₀) :
    ∃ l, RowFaces V N k Θ F₀ x₀ l := by
  have xv := c.down sl.sites hx
  have e (i : Digit.{u} k) := deletion c (c.down ho (N.mem k)) ht xv ((sl.site _ xv).mp hx)
    ((N.lt _ _).mpr i.down.isLt)
  choose l z r using e
  exact ⟨l,fun i => ⟨(sl.face _).mpr (z i),r i⟩⟩

theorem rowLabels {l : Digit.{u} k → S.{u}} (c : Frame V m) (ho : O ∈ V) (hk : K ∈ V)
    (down : ∀ n ∈ O, Normalize.sub n O) (r : RowFaces V N k Θ F₀ x₀ l)
    (fn : SetFunction F₀ K F) :
    ∃ a ∈ V, SetFunction (N.tick k) K a ∧ Linked V (N.tick k) Θ K F₀ F x₀ a ∧
      ∀ i, ∃ b ∈ K, pairSet (l i) b ∈ F ∧ pairSet (N.tick i.down.val) b ∈ a := by
  choose val inside edge using fun i => (fn.2 _ (r i).1).1
  obtain ⟨a,ha,u,w⟩ := clockGraph c ho down hk (N := N) (.refl (N.tick k))
    (fun i => val ⟨i⟩) (fun i => inside ⟨i⟩)
  refine ⟨_,ha,u,?_,fun i => ⟨_,inside i,edge i,w i.down⟩⟩
  intro i hi
  obtain ⟨j,e⟩ := (ticks down (N := N) (.refl (N.tick k))).mp hi
  refine ⟨_,(r ⟨j⟩).1,?_,_,inside ⟨j⟩,edge ⟨j⟩,(shift e).mpr (w j)⟩
  obtain ⟨b,hb,q,cut⟩ := (r ⟨j⟩).2
  refine ⟨_,hb,q.trans (pairSet_congr e.symm (.refl _)),fun x hx y hy => ?_⟩
  rw [cut x hx y hy]
  exact and_congr (not_congr ⟨fun a => a.trans e.symm,fun a => a.trans e⟩) Iff.rfl

variable {l : Digit.{u} k → S.{u}} {j s w e : S.{u}}

def Pick (H : Hosts V) (C : Coding V O K Rl) (N : Clock O) (h j s b a F : S.{u}) (l : Digit.{u} k → S.{u}) :=
  ∀ w ∈ O, ∀ i, ∃ z ∈ H.pool, H.pt h z ∧ pairSet (pairSet (l i) w) z ∈ F ∧
    H.atSlot C h j s b a (N.tick i.down.val) w z

theorem canonicalWord (g : H.Basis C h e) (o : H.Operations h e)
    (pick : Pick H C N h j s b a F l) (hw : w ∈ O) :
    ∃ z ∈ H.pool, H.pt h z ∧ H.actual h F w l (digits k) z ∧
      H.word C h j s b a w (tickList N k) z := by
  have step (L : List (Digit.{u} k)) :
      ∃ z ∈ H.pool, H.pt h z ∧ H.actual h F w l L z ∧
        H.word C h j s b a w (L.map fun i => N.tick i.down.val) z := by
    induction L with
    | nil => exact ⟨_,g.unitIn,g.pt,g.one,g.one⟩
    | cons i L ih =>
      obtain ⟨x,hx,px,edge,slot⟩ := pick w hw i
      obtain ⟨y,hy,py,tail,u⟩ := ih
      obtain ⟨z,hz,pz,mul⟩ := o.total _ hx px _ hy py
      exact ⟨_,hz,pz,⟨_,hx,px,edge,_,hy,tail,mul⟩,_,hx,slot,_,hy,u,mul⟩
  simpa only [digits,tickList,List.map_ofFn,Function.comp_def] using step (digits k)

end IU1795.Ordinary.Transport
end
