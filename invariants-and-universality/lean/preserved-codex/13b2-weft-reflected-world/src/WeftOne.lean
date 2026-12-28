import WeftFactor
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

def Openings (V : ZFCModel.{0}) (f Q : V.obj) :=
  ∀ z, V.mem z Q → Event V (Lookup V V.omega (C V) f z)

theorem old_openings (M : Presentation (tripleOrder W)) (e : Inclusion V E)
    (f : E.obj) : Openings E f (e.j M.carrier) := by
  intro z a
  obtain ⟨x,u,rfl⟩ := (e.members _ _).mp a
  obtain ⟨p,s,H,l,_,_,rfl⟩ := split_triple W ((M.valid _).mp u)
  obtain ⟨X,c,_,m⟩ := projected l e
  rw [e.ordered,e.ordered]
  exact (probe_event c m f (e.j s) (e.j H)).agree fun _ _ => (lookup_iff _ _ _ _ _ _).symm

theorem openings (M : Presentation (tripleOrder W)) (f : V.obj) : Openings V f M.carrier := by
  intro z a
  obtain ⟨p,s,H,l,_,_,rfl⟩ := split_triple W ((M.valid _).mp a)
  obtain ⟨X,c,_,m⟩ := asMap l
  exact (probe_event c m f s H).agree fun _ _ => (lookup_iff _ _ _ _ _ _).symm

def Decides (V : ZFCModel.{0}) (e : Inclusion V E) (Q : V.obj) (f t : E.obj) (G : Set V.obj) :=
  ∀ z, z ∈ G ↔ V.mem z Q ∧ Lookup E E.omega (C E) f (e.j z) t

theorem factor_read (M : Presentation (tripleOrder W)) (z : Generic (tripleOrder W) G)
    (tower : FactorTower e W z) {B f : E.obj} (h : Numbering E B f) :
    ∃ i : Inclusion (Ext (factor_first z)) E, (∀ u, i.j (ck (factor_first z) u) = e.j u) ∧
      ∃ r t, FromStems i (secondFilter z) r ∧ E.mem t (C E) ∧ Captures E f r t ∧
        Decides V e M.carrier f t G := by
  obtain ⟨i,k,r,g,S,w,d⟩ := realize_factor z tower
  obtain ⟨t,b,a⟩ := record_series (W := refresh W (factor_first z))
    (m := real_assignment (factor_first z)) (factor_second z) w h
  refine ⟨i,k,r,t,w,b,a,?_⟩
  intro x
  by_cases v : V.mem x M.carrier
  · have l := (M.valid _).mp v
    obtain ⟨p,s,H,_,_,_,rfl⟩ := split_triple W l
    rw [and_iff_right v,e.ordered,e.ordered,lookup_iff]
    exact (one_entry z i k w d h a l).2
  exact iff_of_false (fun y => v ((M.valid _).mpr (z.valid _ y))) (fun y => v y.1)

end IU13B2.Dyadic.InternalTree.Loom
