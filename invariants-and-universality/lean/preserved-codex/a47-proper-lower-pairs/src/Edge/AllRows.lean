import Edge.Alarm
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

def rowAt (d : Directed.Design M) (O B P R : Real M) (v : N M) :=
  clearRow d O B P R (lo v) (lo (hi v)) (lo (hi (hi v))) (lo (hi (hi (hi v))))
    (lo (hi (hi (hi (hi v))))) (lo (hi (hi (hi (hi (hi v)))))) (hi (hi (hi (hi (hi (hi v))))))

theorem rows_clear (t : ∀ v, rowAt d O B P R v Z) (g : converted d B R Z) (i j : N M) :
    ¬raised d O B P R i j Z := by
  rintro ⟨n,b,w,q,H,u,v,l,m,c⟩
  rw [g.2.2.2] at u
  obtain ⟨e,y⟩ := program_of_le u
  have z := t (cp i (cp j (cp n (cp b (cp e (cp l m))))))
  simp only [rowAt,lo_cp,hi_cp,clearRow,Program.readout_exact y] at z
  exact c (z g w q y v)

theorem alarm_mono (ad : AD M) {s : Directed.Seed M} (u : TLe X U) (v : TLe W V)
    (z : alarm d P X W s) : alarm d P U V s := by
  obtain ⟨n,b,w,q,f⟩ := z
  exact ⟨n,b,w,q,(spec_programs ad).mp (spec_mono (TLe.refl _) u v ((spec_programs ad).mpr f))⟩

/-- Simultaneous over positions and program indices, including nonstandard
indices. Either the fresh group problem has an atomless counterexample,
or no larger-oracle alarm survives at a correctly converted actual root. -/
theorem all_rows (ad : AD M) (h : High J P C) (p : TLe C O) (g : TLe B O)
    (r : Root J P O R) (s : samplers d P) :
    AE (fun Z => converted d B R Z → ∀ i j, ¬raised d O B P R i j Z) ∨
    ∃ i j, obstruction d O B P i j := by
  apply or_iff_not_imp_right.mpr
  intro z
  have q : ChoiceDef M (rowAt d O B P R) := fun v a =>
    rowD₀ s O B R v.lo v.hi.lo v.hi.hi.lo v.hi.hi.hi.lo v.hi.hi.hi.hi.lo
      v.hi.hi.hi.hi.hi.lo v.hi.hi.hi.hi.hi.hi a
  have a (v) : AE (rowAt d O B P R v) :=
    (fixed_row ad h p g r s _ _ _ _ _ _ _).resolve_right (fun y => z ⟨_,_,y⟩)
  exact (Inverse.all_fair ad q a).mono fun _ v b => rows_clear v b

theorem inactive_or_fresh (ad : AD M) (h : High J P C) (p : TLe C B)
    (r : Root J P B R) (s : samplers d P) :
    AE (fun Z => converted d B R Z → ∀ i j,
      let σ := d.seed B R Z
      ¬alarm d P (leftAt σ i) (d.rightAt σ j) σ) ∨ ∃ i j, obstruction d B B P i j := by
  apply (all_rows ad h p (TLe.refl B) r s).imp_left
  intro t
  exact t.mono fun _ v c i j y => v c i j (alarm_mono ad (join_r _ _) (join_r _ _) y)

end Edge
