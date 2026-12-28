import ExpandFormula1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Expand
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic (Arrow part partD)
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
open Normalized (Internal Regular)
open Summands (compose)
variable {C : Cube G V.omega} {i' j' n m : V.N} {u w v l s : V.obj}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
variable {x' y' z' : Point G} {p' : Point C.H} {T : Closure.Self V}
variable {𝒟 : Type} {𝒲 : V.Ctx 𝒟}
open FiniteForm (Triple)
open Values (Linear)
variable {D E : GroupCode V} {B : Cube D V.omega} {L : Cube H V.omega}
variable {R : Presentation V D.carrier}
variable {i j k n m r s : V.N}
variable {x y z : Point C.H}
variable {f g : V.N → Point D}
open Cyclic (Basis whole hull_le)
open Summands (Compatible)
open Signs (put read_put kept putD act actD active codes save saved recover)
variable {φ ψ τ : Point C.H → Point D}
variable {Q : Cube D C.H.carrier}

theorem interpolate (a : Abelian G) (b : Abelian D) (e : Basis (whole G) I)
    (d : Internal φ) (h : Prefix C n φ) (l : Allowed C n φ) :
    ∃ ψ : Point C.H → Point D, Internal ψ ∧ Linear C n ψ ∧ ∀ x, Letters C I n x → ψ x = φ x := by
  let P (k : V.N) := ∃ t, Active C I n k φ (act C.H D t)
  have v : P n.next := by
    refine N.ind (P:=fun k => k ≤ n.next → P k) ?_ ?_ ?_ n.next le_rfl
    · apply DP.imp (DP.leN (DN.read (DF.input V)) (DN.const _ _))
      apply DP.some
      exact activeD (DF.here _) (DN.read (DF.input V).up) d
    · intro _
      refine ⟨save φ,?_⟩
      rw [recover d]
      exact ⟨h,l,fun i t => (not_lt_of_ge i.nonneg t).elim,fun _ _ => rfl⟩
    intro k ih s
    obtain ⟨t,p⟩ := ih (k.lt_next.le.trans s)
    have u := N.lt_next_iff.mp (N.next_le_iff.mp s)
    obtain ⟨F⟩ := rows e a b (active _ _ t) p.2.1 u
    refine ⟨save F.val,?_⟩
    rw [recover F.internal]
    exact F.step e b u p
  obtain ⟨t,p,q,r,s⟩ := v
  exact ⟨_,active _ _ t,⟨p,fun i x y z w => r i (N.lt_next_iff.mpr w) x y z⟩,s⟩

def Rest (C : Cube G V.omega) (I : V.obj) (n k : V.N) (x : Point C.H) :=
  ∀ i, k ≤ i → i ≤ n → part G I (atN C x i)

theorem unique (e : Basis (whole G) I) (d : Internal φ) (f : Internal ψ)
    (h : Linear C n φ) (l : Linear C n ψ) (s : ∀ x, Letters C I n x → φ x = ψ x) : φ = ψ := by
  let P (k : V.N) := ∀ x, Rest C I n k x → φ x = ψ x
  have t : P n.next := by
    refine N.ind (P:=fun k => k ≤ n.next → P k) ?_ ?_ ?_ n.next le_rfl
    · apply DP.imp (DP.leN (DN.read (DF.input V)) (DN.const _ _))
      apply IU16410.DP.allG
      refine DP.imp ?_ (IU16410.DP.eqG (d (DG.read (DF.here _))) (f (DG.read (DF.here _))))
      apply DP.allN
      apply DP.imp (DP.leN (DN.read (DF.input V).up.up) (DN.read (DF.here _)))
      apply DP.imp (DP.leN (DN.read (DF.here _)) (DN.const _ _))
      exact partD G I (C.df (DG.read DF.here1) (DN.read (DF.here _)))
    · exact fun _ x u => s x (fun i => u i i.nonneg)
    intro k ih j x p
    have u := N.lt_next_iff.mp (N.next_le_iff.mp j)
    let g := sectionAt d (n:=n) (i:=k) (fun x y z => h.2 k x y z u) x
    let r := sectionAt f (n:=n) (i:=k) (fun x y z => l.2 k x y z u) x
    have a (y) (t : part G I y) : g.val y = r.val y := by
      apply ih (k.lt_next.le.trans j)
      intro i w m
      rw [read_put]
      rcases w.eq_or_lt with v|v
      · rw [ite_eq_left v.symm]
        exact t
      rw [ite_eq_right v.ne']
      exact p _ (N.next_le_iff.mpr v) m
    have v := Heisenberg.same e g r a (atN C x k)
    change φ (put C x k (atN C x k)) = ψ (put C x k (atN C x k)) at v
    rwa [kept] at v
  exact funext fun x => t x (fun _ p q => (not_lt_of_ge (p.trans q) n.lt_next).elim)

end Expand
end Interval
end IU1636.Relative
