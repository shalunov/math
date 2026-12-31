import Directed.TightBook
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


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {D₀ E R₀ S₀ : Real M → Prop} {L r : N M}
variable {R : N M → N M → Real M → Prop} {P₀ : N M → Prop} {Q₀ : N M → N M → Prop}
variable {G₀ : Real M → Real M} {g₀ : Fn M} {U₀ : N M → N M → Real M → Prop}
variable {T : N M → Real M → Real M}

variable {V₀ : N M → Real M → Prop}

theorem gate_exists (ad : AD M) (d : Region M D) :
    ∃ f E, Gate D f E := by
  let L := fun n z => approx D (accepts z) (S (S n))
  have p : SeqDef M L := by
    intro Γ A _ v n z
    apply coverD (F:=fun w x => ¬(D x ↔ accepts (v w) x)) n.s.s
    let x := RV.view (V.last A.up)
    exact ((d x).iff (acceptsD z.up.up x)).neg
  have a (n) : ∃ z, L n z := by
    let T := fun i x => i = (0:N M) ∧ D x
    have s : ChoiceDef M T := fun i x => (i.eq (Num.const _)).and (d x)
    have v : Disjoint T := fun _ _ _ h k => h.1.trans k.1.symm
    obtain ⟨U,m,r,h,g⟩ := table_code ad s v (S (S n))
    refine ⟨cp m r,h.sub ?_⟩
    intro x b
    apply Classical.byContradiction
    intro y
    apply b
    unfold accepts
    rw [lo_cp,hi_cp]
    simpa only [T,true_and,assigned] using g x y 0
  let f := fun n => minim (L n)
  have z : Inside f := graph_exists (minD (P:=fun x => L (asN M x))
    (p (Num.norm (V.root M)).up (Num.norm (V.last _))))
  refine ⟨fun j => lo (f j),fun j => accepts (f j),?_,?_,?_,?_⟩
  · exact graph_exists (((FnV.fixed z).call (Num.norm (V.root M))).lo)
  · exact fun i x => acceptsD ((FnV.fixed z).call i) x
  · exact fun _ => assignedL _ _ _
  exact fun j => (min_spec (p.row j) (a j)).1

def gated (f : Fn M) (i : N M) (V₀ : N M → Real M → Prop) (j v : N M) :=
  meet (cell f j i v) (V₀ j)

theorem gated_row (h : Inside f) (t : Tight f k T) (q : i < k) (a : Gate D g₀ V₀) :
    RowsAt (T i) D (fun j => plus (span f j) (g₀ j)) (gated f i V₀) where
  level := graph_exists ((spanD h (Num.norm (V.root M))).add
    ((FnV.fixed a.1).call (Num.norm (V.root M))))
  test := fun j v x => (cellD h j (Num.const _) v x).and (a.2.1 j x)
  clopen := fun j v => meetL ((cellL f j i v).upward (leP _ _)) ((a.2.2.1 j).upward (leQ _ _))
  disjoint := fun _ _ _ _ b c => Eq.trans (Eq.symm b.1) c.1
  correct := by
    intro j
    apply ((t j).either (a.2.2.2 j)).sub
    intro x y
    apply or_iff_not_imp_left.mpr
    intro w z
    apply y
    intro v
    unfold gated meet cell
    rw [(not_not.mp w) i q,z]
    exact ⟨fun a => ⟨a.2,a.1.symm⟩,fun a => ⟨a.2.symm,a.1⟩⟩

end Predictor

end Directed
