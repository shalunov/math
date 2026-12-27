import IU222TraceFlags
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

def GoodMoves (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (g : Fn M) (r : Real M) :=
  Safe E r ∧ ∀ i, i < n → ∀ a, TaggedMotion k f G n E T b d g a (install (f i) r)

theorem goodMovesD (h : Chart k f) (G : M.obj) (E : Real M) (n : N M)
    (t : Indices M T) (b : N M) (y : Chart d g) :
    Region M (GoodMoves k f G E n T b d g) := by
  intro Γ A r e
  let i := Num.norm (V.last A)
  let a := Num.norm (V.last A.up)
  exact (clearD acts E e).and (D.allN ((i.lt (Num.const _)).imp (D.allN
    (motionBoundD (domainD h n E) (residualD k) (observeD h (receivedD G t))
      (liftedD h G n) b y a (installD ((FnV.fixed h.1).call i.up) e.up.up)))))

theorem close_move (h : Chart k f) (l : n ≤ pow k) (t : Indices M T) (y : Chart d g)
    (e : GoodMoves k f G E n T b d g r) (p : i < n) (m : Motion b d a v w) :
    Close (traceAt k f G E n T b d r i v)
      (traceAt k f G E n T b d (act a r) (liftLabel G n a i r) w) := by
  obtain ⟨u,z⟩ := chart_install h (tll p l) r
  have D₀ : Domain k f n E (install (f i) r) := by
    unfold Domain; rw [u,z]; exact ⟨p,e.1⟩
  obtain ⟨c,A⟩ := e.2 i p a m.1 D₀
  refine ⟨c,fun j => ?_⟩
  obtain ⟨B,q⟩ := A j
  exact ⟨B,fun z g => ll (price_budget h (tll p l) m y G E n t z j r) (q z g)⟩

theorem ball_move (h : Chart k f) (l : n ≤ pow k) (t : Indices M T) (y : Chart d g)
    (c : StreamD M W) (e : GoodMoves k f G E n T b d g r) (p : i < n)
    (m : Motion b d a v w) :
    Ball k f G E n T b d W r i (Cyl v d) ↔
      Ball k f G E n T b d W (act a r) (mate G n r (act a r) i) (Cyl w d) := by
  rw [in_ball,in_ball]
  exact close_iff (traceAtD h G E n t b d r i v) (traceAtD h G E n t b d _ _ w) c
    (close_move h l t y e p m)

end Directions
end IU222FO.Decode
