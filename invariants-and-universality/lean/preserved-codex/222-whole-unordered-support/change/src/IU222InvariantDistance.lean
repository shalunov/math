import IU222TraceMotion
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Directions
open IU863.Labels.Walsh (toggleBit toggled toggleD)
set_option maxHeartbeats 8000000
variable {d n i j p q k b : N M} {s t r u v w x C E : Real M} {G : M.obj}
    {R : Real M → Real M → Prop} {F : Real M → N M → N M → Prop}


variable {T L : N M → Real M → N M} {f g : Fn M} {a z : N M} {W : Stream M}

theorem invariant_ball (ad : AD M) (o : Obstruction x n G C E)
    (h : Chart k f) (l : n ≤ pow k) (t : Indices M T) (b : N M)
    (v : 0 < d) (y : Chart d g) (c : StreamD M W) :
    AlmostFixed G n b d (Ball k f G E n T b d W) (GoodMoves k f G E n T b d g) := by
  refine ⟨ballD h G E n t b d c,goodMovesD h G E n t b y,
    tagged_all ad o h l t b v y,?_,?_,?_⟩
  · intro r i e p w _ s _
    have z := ball_move h l t y c e p (edit_motion b d b w s)
    rwa [act_prefix] at z
  · intro r i e p j a s _
    have z := ball_move h l t y c e p (shear_motion a a b 0 s)
    rwa [act_shear a a,turn,ite_eq_left rfl] at z
  intro r i e p j q a u ne s _
  have z := ball_move h l t y c e p (shear_motion a u b 0 s)
  rwa [act_shear a u,turn,ite_eq_right ne] at z

def Anchor (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (L : N M → Real M → N M) (a : N M)
    (W : Stream M) :=
  ∀ Q, AE M Q → ∃ r, Q r ∧ ∃ i, i < n ∧ L i r = a ∧
    ∃ v, Nonzero d v ∧ Close (traceAt k f G E n T b d r i v) W

theorem classify_ball (ad : AD M) (o : Obstruction x n G C E)
    (h : Chart k f) (l : n ≤ pow k) (t : Indices M T)
    (v : 0 < d) (y : Chart d g) (e : Labeling G E n b d L) (c : StreamD M W) :
    ∃ H, LocalPred M H ∧ AE M (fun r => ∀ i, i < n → ∀ s, Nonzero d s →
      (Close (traceAt k f G E n T b d r i s) W ↔ H (L i r))) := by
  obtain ⟨H,m,z⟩ := e.classifies _ _ (invariant_ball ad o h l t b v y c)
  exact ⟨H,m,z.imp fun _ u _ p _ q => (in_ball _ _ _ _ _ _ _ _ _ _ _ _).symm.trans (u _ p _ q)⟩

theorem straighten_from_anchor (ad : AD M) (o : Obstruction x n G C E)
    (h : Chart k f) (l : n ≤ pow k) (t : Indices M T)
    (v : 0 < d) (y : Chart d g) (e : Labeling G E n b d L) (c : StreamD M W)
    (z : Anchor k f G E n T b d L a W) :
    AE M (fun r => ∀ i, i < n → L i r = a → ∀ s, Nonzero d s →
      Close (traceAt k f G E n T b d r i s) W) := by
  obtain ⟨H,_,q⟩ := classify_ball ad o h l t v y e c
  obtain ⟨r,j,i,p,g,s,u,w⟩ := z _ q
  have m := (j _ p s u).mp w
  rw [g] at m
  exact q.imp fun _ f _ k y _ u => (f _ k _ u).mpr (y.symm ▸ m)

end Directions
end IU222FO.Decode
