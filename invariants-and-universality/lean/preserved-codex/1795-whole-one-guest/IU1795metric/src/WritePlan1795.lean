import ReadPlan1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable (L : Rules c W N)
variable {F : Type} [Fintype F] [Zero F] {k : ℕ} {p : Fin k → ℕ × ℕ}
  {u₀ : Site W →₀ F} {l : Finset (Site W)}

theorem writePlan {l : Fin k → Finset (Site W)} (q : Vector V W N F v)
    (read : Reads N v u₀) (h : Plan L u₀ p l) : Record L v (sheet N p) := by
  choose d hd e num using fun i => putCount L (l i)
  have sub (i) : Normalize.sub (d i) W := by
    intro x hx
    obtain ⟨_,_,r⟩ := (e i).1 _ hx
    exact (PSet.Mem.congr_left r).mpr (repMem _)
  obtain ⟨U,hu,power⟩ := c.power L.inside
  obtain ⟨g,hg,fn,edge⟩ := clockGraph (N := N) c L.omega L.down hu (.refl _) d
    (fun i => (power _ (hd i)).mpr (PSet.subset_iff.mpr (sub i)))
  refine ⟨g,hg,fun z hz => ?_⟩
  obtain ⟨i,t⟩ := seqMem.mp hz
  obtain ⟨x,hx⟩ := h.used i
  obtain ⟨n,hn,r,hr,good,cover⟩ := h.legal i
  have eq := L.arity _ _ good x (cover x hx)
  rw [h.degree i x hx] at eq
  have small : Normalize.sub (d i) r := by
    intro y hy
    obtain ⟨a,ha,u⟩ := (e i).1 _ hy
    exact (PSet.Mem.congr_left u).mpr (cover a ha)
  have piece := L.shrink _ _ good _ (hd i) small
  refine ⟨_,N.mem i.val,_,N.mem (p i).1,_,N.mem (p i).2,t,_,hd i,edge i,
    (Relation.congr L.form (c.down L.omega hn) (hd i) eq (.refl _)).mp piece,
    ⟨⟨_,(e i).2 x hx,repMem x⟩,?_⟩,h.width i ▸ num i,?_⟩
  · intro y hy
    obtain ⟨a,ha,u⟩ := (e i).1 _ hy
    refine ⟨sub i _ hy,(onSupport c L.omega q read (sub i _ hy)).mp ?_⟩
    have b := ((ptEq (sub i _ hy) (repMem a)).mpr u).trans (ptRep _)
    rw [b]
    exact h.active i ha
  intro j _ ne t _ r y hy v
  obtain ⟨b,hb⟩ := (ticks L.down (N := N) (.refl (N.tick k))).mp (typed fn r).1
  have dis := h.apart i b (fun h => ne (h.symm ▸ hb))
  have u := unique fn ((shift hb).mp r) (edge b)
  obtain ⟨a,ha,l⟩ := (e i).1 _ hy
  exact Finset.disjoint_left.mp dis ha
    (((e b).mem a).mp ((PSet.Mem.congr_left l).mp ((PSet.Mem.congr_right u).mp v)))

end IU1795.Ordinary.Fourth
end
