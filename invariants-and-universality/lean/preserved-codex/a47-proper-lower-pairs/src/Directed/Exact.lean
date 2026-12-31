import Directed.Decoder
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

namespace Design
variable {d : Design M} {s₀ : Seed M} {t₀ : Report M}

theorem CheckAt.transport (g : DegreeMap J) (t : d.CheckAt J P C X W s₀ i j)
    (a : degree X = degree U) (b : degree W = degree V) : d.CheckAt J P C U V s₀ i j := by
  obtain ⟨o,e,w,m,n⟩ := t
  have l := (degree_eq _ _).mp a
  have r := (degree_eq _ _).mp b
  refine ⟨o,e.change g a b,?_,m.trans l.1,n.trans r.1⟩
  intro j c h
  refine ⟨fun v => (w j c h).mp (spec_mono (TLe.refl _) l.2 r.2 v),
    fun v => spec_mono (TLe.refl _) l.1 r.1 ((w j c h).mpr v)⟩

theorem decode_invariant (h : High J P C) (g : DegreeMap J)
    (a : degree X = degree U) (b : degree W = degree V) :
    d.decode J P C X W = d.decode J P C U V := by
  have tr {X W U V : Real M} (a : degree X = degree U) (b : degree W = degree V)
      {t : Report M} (v : d.decode J P C X W = some t) :
      d.decode J P C U V = some t := by
    obtain ⟨s,i,j,t,e⟩ := (decode_spec h).mp v
    exact (decode_spec h).mpr ⟨s,i,j,t.transport g a b,e⟩
  cases u : d.decode J P C X W with
  | some r => exact (tr a b u).symm
  | none =>
    cases v : d.decode J P C U V with
    | none => rfl
    | some r => have w := tr a.symm b.symm v; rw [u] at w; exact w

/-- The equation for exactness uses the decoded names, in order. -/
def Exact (d : Design M) (J : Real M → M.obj) (P C X W : Real M) :=
  ∃ r, d.decode J P C X W = some r ∧ degree r.left = degree X ∧ degree r.right = degree W

theorem exact_iff (h : High J P C) (g : DegreeMap J) :
    d.Exact J P C X W ↔ ∃ s i j, d.Original J P C s i j ∧
      degree (leftAt s i) = degree X ∧ degree (d.rightAt s j) = degree W := by
  constructor
  · rintro ⟨r,v,l,t⟩
    obtain ⟨s,i,j,c,rfl⟩ := (decode_spec h).mp v
    exact ⟨_,_,_,c.1,l,t⟩
  rintro ⟨s,i,j,o,l,t⟩
  exact ⟨_,(decode_invariant h g l t).symm.trans (o.read h),l,t⟩

theorem Original.enlarge (h : High J P C) (o : d.Original J P C s₀ i j)
    (z : Edge J C (join P (d.root s₀)) X W)
    (a : TLe (leftAt s₀ i) X) (b : TLe (d.rightAt s₀ j) W)
    (v : ∀ q e, Spec P (join P (d.root s₀)) X W q e ↔
      Spec P (join P (d.root s₀)) (leftAt s₀ i) (d.rightAt s₀ j) q e) :
    d.decode J P C X W = some (d.report s₀ i j) := by
  apply (decode_spec h).mpr
  refine ⟨s₀,i,j,⟨o,z,?_,a,b⟩,rfl⟩
  exact fun j b t => (v _ _).trans (o.2.2.2.2.2.2 j b t)

theorem Original.fresh (h : High J P C) (ad : AD M) (o : d.Original J P C s₀ i j) :
    AE (fun Y => Edge J C (join P (d.root s₀)) (join (leftAt s₀ i) Y)
      (join (d.rightAt s₀ j) Y) →
      d.decode J P C (join (leftAt s₀ i) Y) (join (d.rightAt s₀ j) Y) =
        some (d.report s₀ i j)) :=
  (spectrum_fresh ad P (join P (d.root s₀)) (leftAt s₀ i) (d.rightAt s₀ j)).mono
    fun _ v e => o.enlarge h e (join_l _ _) (join_l _ _) v

/-- If both ordered records exist on comparable pairs, strict growth
of either recorded coordinate precludes exactness at the larger pair. -/
theorem loses_exact (h : High J P C) (o : d.decode J P C X W = some t₀)
    (a : TLe X U) (b : TLe W V) (p : J X = J U) (g : ¬TLe U X ∨ ¬TLe V W) :
    ¬d.Exact J P C U V := by
  rintro ⟨r,v,l,t⟩
  have z := decode_rigid h o v p a b
  obtain ⟨s,i,j,w,rfl⟩ := (decode_spec h).mp o
  subst r
  rcases g with m|m
  · exact m (((degree_eq _ _).mp l).2.trans w.2.2.2.1)
  exact m (((degree_eq _ _).mp t).2.trans w.2.2.2.2)

end Design
end Directed
