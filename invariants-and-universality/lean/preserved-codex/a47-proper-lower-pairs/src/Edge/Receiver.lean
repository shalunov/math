import Edge.AllRows
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {F H : Real M → Prop}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

open Directed Directed.Design
variable {J : Real M → M.obj} {O : Real M} {d : Directed.Design M}
variable {φ : Real M → Real M}

/-- A program for the fair-bit name of the opposite endpoint at a fixed
vertex. Its pushforward condition is precisely the earlier receiver's
ordinary null-set condition. No spectrum or meet appears here. -/
def coordinate (X R B W : Real M) :=
  ∃ e φ, Inverse.nonsingular φ ∧
    (∀ Z Y, atom e X Y Z → φ Z = Y) ∧ atom e X (φ R) R ∧ TLe W (join B (φ R))

theorem nonsingular_of_open
    (v : ∀ U k, Bound U k → Thin (fun Z => OpenAt U k (φ Z)) k) :
    Inverse.nonsingular φ := by
  intro F _ z i
  obtain ⟨U,l,r⟩ := z i
  exact (v U i l).sub fun _ a => r _ a

/-- A fixed program suffices for the pointwise part of the input. -/
theorem coordinate_of_readout (e : N M) (p : atom e X Y R) (b : TLe W (join B Y))
    (v : ∀ U k, Bound U k → Thin (fun Z => OpenAt U k (Program.readout (join X Z) e)) k) :
    coordinate X R B W := by
  refine ⟨e,fun Z => Program.readout (join X Z) e,nonsingular_of_open v,
    fun _ _ h => Program.readout_exact h,?_⟩
  dsimp only
  rw [Program.readout_exact p]
  exact ⟨p,b⟩

theorem coordinate_weak (w : Weak X R) (u : coordinate X R B W) :
    ∃ Y, Weak X Y ∧ TLe W (join B Y) := by
  obtain ⟨e,φ,p,v,b,c⟩ := u
  refine ⟨φ R,?_,c⟩
  intro D d z h
  have a := p (fun Z => ¬lim D Z) (fun y => (limR d y).neg)
    (fun i => (z i).sub fun _ q => not_not.mp q)
  apply w _ (through_stages e (TLe.refl _) d)
  · intro i
    apply (a i).sub
    intro Z t g
    obtain ⟨Y,y,l⟩ := (through_iff d).mp t
    exact g ((v Z Y y).symm ▸ l)
  exact (through_iff d).mpr ⟨φ R,b,h⟩

theorem coordinate_meet (ad : AD M) (h : High J P C) (p : TLe C B)
    (r : Root J P B R) (x : TLe B X) (y : TLe B W) (g : J X = J B)
    (u : coordinate X R B W) : Inverse.glb X W B := by
  obtain ⟨_,w,v⟩ := coordinate_weak
    (actual_weak ad h (p.trans x) (R:=R) ⟨r.1,g.trans r.2⟩) u
  exact ⟨x,y,fun _ a b => weak_atom w x a (b.trans v)⟩

theorem ordinary_weak {F L : Real M → M.obj} (ad : AD M) (f : DegreeMap F)
    (g : DegreeMap L) (v : Inverse.doubleBound L) (h : Inverse.imageLaw F P) (A₀ : Real M) :
    ∃ J : Real M → M.obj, DegreeMap J ∧ (∀ x y, L x = degree y → J x = F y) ∧
      ∃ C, TLe A₀ C ∧ High J P C ∧ ∀ X, TLe C X → ∀ R, Root J P X R → Weak X R := by
  obtain ⟨H,a,rfl⟩ := (degree_graph_iff F).mp f
  obtain ⟨C,l,z⟩ := high_exists ad a v (h.translated f) A₀
  refine ⟨_,Inverse.composed_degree a g,?_,C,l,z,fun _ x _ r => actual_weak ad z x r⟩
  intro x y e
  exact congrArg (IU823FO.read M H) e

/-- Both exceptional branches in the directed realization at once. The
chart and label hypotheses may be discharged after the chart tape is
drawn. A failure produces an independent-input, fixed-coin witness. -/
theorem directed_reduction (ad : AD M) (h : High J P C) (p : TLe C B) (g : TLe B O)
    (r : Root J P B R) (y : J O = J B) (s : samplers d P) :
    AE (fun Z => converted d B R Z → ∀ i j,
      let σ := d.seed B R Z
      let X := leftAt σ i
      let W := d.rightAt σ j
      J X = J B → (channel X R B W ∨ coordinate X R B W) →
        ¬alarm d P (join O X) (join O W) σ ∧ ¬alarm d P X W σ ∧
        Inverse.glb X W B ∧ ¬∃ U, TLe U X ∧ TLe U W ∧ ¬TLe U B) ∨
      ∃ i j, obstruction d O B P i j := by
  apply (all_rows ad h (p.trans g) g (R:=R) ⟨r.1,y.trans r.2⟩ s).imp_left
  intro a
  apply a.mono
  intro Z u t i j
  dsimp only
  intro l c
  have m : Inverse.glb (leftAt (d.seed B R Z) i) (d.rightAt (d.seed B R Z) j) B := by
    rcases c with v|v
    · obtain ⟨_,w,b⟩ := actual_channel ad h p r (join_l _ _) l v
      exact ⟨join_l _ _,join_l _ _,fun _ z q => weak_atom w (join_l _ _) z (q.trans b)⟩
    exact coordinate_meet ad h p r (join_l _ _) (join_l _ _) l v
  have q := u t i j
  exact ⟨q,fun b => q (alarm_mono ad (join_r _ _) (join_r _ _) b),
    m,fun ⟨_,v,w,b⟩ => b (m.2.2 _ v w)⟩

end Edge
