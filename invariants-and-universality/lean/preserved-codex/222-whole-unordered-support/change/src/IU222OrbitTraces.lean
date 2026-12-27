import IU222TaggedBound
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {G : M.obj} {x C E r s : Real M} {P : Real M → Prop}
    {F : N M → Real M → Real M} {U T : N M → Real M → N M}
    {D₀ : N M → N M → Real M → N M → N M}
    {n m B w h a i j : N M}

def Allowed (m w h : N M) := ∀ t, t < h → letter w t < m

theorem allowedD (m w : N M) {h : Γ → N M} (u : Num A h) :
    D A (fun z => Allowed m w (h z)) := by
  let t := Num.norm (V.last A)
  exact D.allN ((t.lt u.up).imp ((letterD (Num.const _) t).lt (Num.const _)))

theorem Allowed.prev (e : Allowed m w (S h)) : Allowed m w h :=
  fun t v => e t (trans v (next _))

def Regular (G : M.obj) (x E : Real M) (n : N M) := Orbit x (Residue (fun _ => True) G x E n)

theorem regularD (G : M.obj) (x E : Real M) (n : N M) : Region M (Regular G x E n) :=
  orbitD x (residueD sureD G x E n)

theorem regular_ae (ad : AD M) (z : Obstruction x n G C E) : AE M (Regular G x E n) :=
  orbit_ae ad x (residueD sureD G x E n) (residue_ae ad z sureD)

theorem next_regular (sys : Symmetries x m F) (z : Regular G x E n r) (l : a < m) :
    Edge x E r (F a r) ∧ Regular G x E n (F a r) := by
  obtain ⟨f,g,b,d,e,p,q,t,v⟩ := sys a l
  rw [v]
  exact orbit_edge z d e p q t

theorem trace_regular (f : Signals M F) (sys : Symmetries x m F)
    (z : Regular G x E n r) (l : Allowed m w h) :
    Edge x E r (follow F w h r) ∧ Regular G x E n (follow F w h r) := by
  refine D.ind (r:=fun t => Allowed m w t →
    Edge x E r (follow F w t r) ∧ Regular G x E n (follow F w t r)) ?_ ?_ ?_ h l
  · let t := Num.norm (V.root M)
    let a := followD f (Num.const w) t (RV.const r)
    exact (allowedD m w t).imp ((edgeD x E (RV.const r) a).and (regularD G x E n a))
  · intro _
    rw [follow_zero f]
    exact ⟨⟨(orbit_self z).1,(orbit_self z).1,rfl⟩,z⟩
  intro t a b
  rw [follow_s f]
  obtain ⟨u,v⟩ := a b.prev
  obtain ⟨j,k⟩ := next_regular sys v (b _ (next _))
  exact ⟨u.comp j,k⟩

def traceLabel (G : M.obj) (n : N M) (F : N M → Real M → Real M)
    (w h i : N M) (r : Real M) := mate G n r (follow F w h r) i

theorem traceLabelD (G : M.obj) (n : N M) (f : Signals M F)
    {w h i : Γ → N M} {r : Γ → Real M} (a : Num A w) (b : Num A h)
    (c : Num A i) (u : RV A r) :
    Num A (fun t => traceLabel G n F (w t) (h t) (i t) (r t)) :=
  mateD G n u (followD f a b u) c

theorem trace_start (o : Obstruction x n G C E) (f : Signals M F)
    (z : Regular G x E n r) (l : i < n) (w : N M) :
    traceLabel G n F w 0 i r = i := by
  rw [traceLabel,follow_zero f]
  have t : Edge x E r r := ⟨(orbit_self z).1,(orbit_self z).1,rfl⟩
  obtain ⟨j,e⟩ := matching o t l
  exact o.distinct _ _ (good_value o.borel t.1) _ _ j l e.symm

theorem trace_step (o : Obstruction x n G C E) (f : Signals M F)
    (sys : Symmetries x m F) (z : Regular G x E n r) (l : i < n) (v : Allowed m w (S h)) :
    traceLabel G n F w (S h) i r =
      mate G n (follow F w h r) (F (letter w h) (follow F w h r)) (traceLabel G n F w h i r) := by
  obtain ⟨e,u⟩ := trace_regular f sys z v.prev
  rw [traceLabel,follow_s f]
  exact (compose_match o e (next_regular sys u (v _ (next _))).1 l).symm

end IU222FO.Decode
