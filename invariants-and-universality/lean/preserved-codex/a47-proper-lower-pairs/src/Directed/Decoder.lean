import Directed.Design
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

/-- The ordered, seven-coordinate record. -/
structure Report (M : Model.{u}) where
  base : Real M
  root : Real M
  chart : Real M
  first : N M
  second : N M
  left : Real M
  right : Real M

namespace Design
variable (d : Design M)
def report (s : Seed M) (i j : N M) : Report M :=
  ⟨s.base,d.root s,s.chart,i,j,leftAt s i,d.rightAt s j⟩

/-- Tests on the proposed record alone. They include re-computation
of the spectrum at the named vertices and the actual greatest lower
Turing degree test. -/
def Original (J : Real M → M.obj) (P C : Real M) (s : Seed M) (i j : N M) :=
  d.Valid s ∧ MartinLof P (d.root s) ∧ TLe C s.base ∧
  J s.base = degree (join P (d.root s)) ∧
  Edge J C (join P (d.root s)) (leftAt s i) (d.rightAt s j) ∧
  glb (leftAt s i) (d.rightAt s j) s.base ∧
  Tagged d P (join P (d.root s)) (leftAt s i) (d.rightAt s j) s

def CheckAt (J : Real M → M.obj) (P C X W : Real M) (s : Seed M) (i j : N M) :=
  d.Original J P C s i j ∧ Edge J C (join P (d.root s)) X W ∧
  Tagged d P (join P (d.root s)) X W s ∧ TLe (leftAt s i) X ∧ TLe (d.rightAt s j) W

def Appears (J : Real M → M.obj) (P C X W : Real M) (t : Report M) :=
  ∃ s i j, d.CheckAt J P C X W s i j ∧ t = d.report s i j

def decode (J : Real M → M.obj) (P C X W : Real M) :=
  if h : ∃ t, d.Appears J P C X W t then some h.choose else none

variable {d : Design M} {s₀ s₁ : Seed M} {t₀ t₁ : Report M}

theorem CheckAt.rigid (h : High J P C) (u : d.CheckAt J P C X W s₀ i j)
    (v : d.CheckAt J P C U V s₁ k l) (p : J X = J U) (a : TLe X U) (b : TLe W V) :
    s₀ = s₁ ∧ i = k ∧ j = l := by
  obtain ⟨o,e,w,f,g⟩ := u
  obtain ⟨_,m,n,y,z⟩ := v
  have eq := e.1.2.1.symm.trans (p.trans m.1.2.1)
  have t := w.rigid n ((degree_eq _ _).mp eq).1 a b
  subst s₁
  refine ⟨rfl,?_,?_⟩
  · apply Classical.byContradiction
    intro u
    have r := pair_recovers u (((join_r _ _).trans f).trans a) ((join_r _ _).trans y)
    exact h.omits m.1.1 m.1.2.1 ((implement_le o.1.1).trans r.1)
  apply Classical.byContradiction
  intro u
  have r := pair_recovers u (((join_r _ _).trans g).trans b) ((join_r _ _).trans z)
  exact h.omits m.2.1.1 m.2.1.2.1 ((implement_le o.1.1).trans r.1)

theorem Appears.rigid (h : High J P C) (u : d.Appears J P C X W t₀)
    (v : d.Appears J P C U V t₁) (p : J X = J U) (a : TLe X U) (b : TLe W V) :
    t₀ = t₁ := by
  obtain ⟨s,i,j,q,rfl⟩ := u
  obtain ⟨s',k,l,r,rfl⟩ := v
  obtain ⟨rfl,rfl,rfl⟩ := q.rigid h r p a b
  rfl

theorem decode_spec (h : High J P C) :
    d.decode J P C X W = some t₀ ↔ d.Appears J P C X W t₀ := by
  unfold decode
  split
  · rename_i c
    rw [Option.some.injEq]
    exact ⟨by rintro rfl; exact c.choose_spec,
      fun t => c.choose_spec.rigid h t rfl (TLe.refl _) (TLe.refl _)⟩
  rename_i c
  exact iff_of_false (by simp) (fun t => c ⟨_,t⟩)

theorem decode_none :
    d.decode J P C X W = none ↔ ¬∃ s i j, d.CheckAt J P C X W s i j := by
  unfold decode
  split
  · rename_i v
    obtain ⟨_,s,i,j,h,_⟩ := v
    exact iff_of_false (by simp) (fun t => t ⟨s,i,j,h⟩)
  rename_i v
  exact iff_of_true rfl (fun ⟨s,i,j,q⟩ => v ⟨_,s,i,j,q,rfl⟩)

theorem decode_rigid (h : High J P C) (u : d.decode J P C X W = some t₀)
    (v : d.decode J P C U V = some t₁) (p : J X = J U) (a : TLe X U) (b : TLe W V) :
    t₀ = t₁ :=
  ((decode_spec h).mp u).rigid h ((decode_spec h).mp v) p a b

theorem Original.read (h : High J P C) (o : d.Original J P C s₀ i j) :
    d.decode J P C (leftAt s₀ i) (d.rightAt s₀ j) = some (d.report s₀ i j) := by
  apply (decode_spec h).mpr
  exact ⟨s₀,i,j,⟨o,o.2.2.2.2.1,o.2.2.2.2.2.2,TLe.refl _,TLe.refl _⟩,rfl⟩
end Design
end Directed
