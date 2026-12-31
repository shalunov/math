import FirstJump.Internal.Shifted.Density
import FirstJump.Prescribed.Native
import YuProgram

/-! Internal localization. The pair code for the two forward indices and
the reverse index ranges over all naturals of the ambient model. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal.Shifted (AE NearFull dense_cylinder random_ae)
open FirstJump.Prescribed.Internal (OneGeneric)
noncomputable section
namespace LeastPred.Internal
open Classical Computes
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A G R V Z X Y : Real M} {i j k e w : N M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800


def input (A G R : Real M) := join (join A G) R
def Runs (e : N M) (X Y : Real M) := Finite.Implements X e (bit Y)

theorem Runs.le (r : Runs e X Y) : TLe Y X := by
  let P := fun i w => Finite.Verified X (hi w) ∧ Finite.Row (hi w) e i (lo w)
  have v : Check (bit X) (fun z => P (lo z) (hi z)) :=
    (Finite.verifiedPC X ident.right.right).both
      (Finite.rowPC ident.right.right (kon e) ident.left ident.right.left)
  obtain ⟨f,p,q⟩ := choose_check (P:=P) v (by
    intro i
    obtain ⟨u,l,t⟩ := (r i _).mpr rfl
    exact ⟨cp (bit Y i) u,by simp only [P,lo_cp,hi_cp];exact ⟨l,t⟩⟩)
  exact p.left.cong fun a => ((r a _).mp ⟨_,q a⟩).symm

theorem runs_iff (X Y : Real M) : (∃ e, Runs e X Y) ↔ TLe Y X :=
  ⟨fun ⟨_,h⟩ => h.le,fun h => Finite.compile h⟩

def Fails (A G R : Real M) (i j k : N M) (V Z : Real M) :=
  Runs i (input A G R) V ∧ Runs j (input A G R) Z ∧ Runs k (input A V Z) G ∧
  MartinLof (join A V) Z ∧ ¬ TLe G (join A V)

def failure (A G : Real M) (e : N M) (R : Real M) :=
  ∃ V Z, Fails A G R (lo e) (lo (hi e)) (hi (hi e)) V Z

theorem failureD (A G : Real M) : ChoiceDef M (failure A G) := by
  intro Γ C E R e r
  apply D.exR
  apply D.exR
  let X := ((RV.const A).join (RV.const G)).join r.up.up
  let v := (RV.view (V.last C)).up
  let z := RV.view (V.last C.up)
  let y := (RV.const A).join v
  let k := e.up.up
  exact (Program.implementsD X k.lo v).and ((Program.implementsD X k.hi.lo z).and
    ((Program.implementsD (y.join z) k.hi.hi (RV.const G)).and
      ((mlD y z).and (D.TLe (RV.const G) y).neg)))

def Recovers (A G R : Real M) :=
  ∀ V Z, TLe V (input A G R) → TLe Z (input A G R) →
    MartinLof (join A V) Z → TLe G (input A V Z) → TLe G (join A V)

theorem recovers_iff : Recovers A G R ↔ ∀ e, ¬failure A G e R := by
  constructor
  · rintro h e ⟨V,Z,l,t,y,r,d⟩
    exact d (h V Z l.le t.le r y.le)
  intro h V Z a b d u
  obtain ⟨i,l⟩ := (runs_iff _ _).mpr a
  obtain ⟨j,t⟩ := (runs_iff _ _).mpr b
  obtain ⟨k,v⟩ := (runs_iff _ _).mpr u
  apply Classical.byContradiction
  intro n
  apply h (cp i (cp j k))
  simp only [failure,lo_cp,hi_cp]
  exact ⟨_,_,l,t,v,d,n⟩

theorem ae_recovers_iff (ad : AD M) (A G : Real M) :
    AE (Recovers A G) ↔ ∀ e b, Thin (failure A G e) b := by
  constructor
  · intro h e b
    exact (h b).sub fun _ p q => recovers_iff.mp q e p
  intro h b
  apply (thin_sum (k:=b) ad (failureD A G) (fun e => h e _)).sub
  intro R p
  exact not_forall.mp (fun q => p (recovers_iff.mpr q)) |>.imp fun _ => not_not.mp

theorem localize (ad : AD M) (h : ¬AE (Recovers A G)) :
    ∃ e w, NearFull (failure A G e) w := by
  obtain ⟨e,u⟩ := not_forall.mp (fun f => h ((ae_recovers_iff ad A G).mpr f))
  obtain ⟨b,z⟩ := not_forall.mp u
  exact ⟨e,dense_cylinder ad (fun x => failureD A G (Num.const e) x) ⟨b,z⟩⟩

end LeastPred.Internal
