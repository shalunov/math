import IU225FrozenLoss
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Necessity
open IU225.Avoid IU225.Shuffle IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {A B : ListCode M} {a b c d E F H Z : M.obj} {q x y z i j : N M}

open IU225.AEToFull

def ReadsBlock (A B : ListCode M) (F : M.obj) (q : N M) (R : M.obj) :=
  ∀ a, Exact A a → Rows A a → ∀ b, Image A B F a b →
    ∀ t, Value M R a t ↔ Appears B q b t

/-- A blank block cannot arise from an atom. Its empty-support member
can be lost by redrawing a single, fixed input position. -/
theorem blank_loss {R : M.obj} (ad : AD M) (f : Arrow A B F) (p : Pushes A B F)
    (h : Blank A B F q) (g : FiniteOutput A R) (e : ReadsBlock A B F q R) :
    ∃ i, A.Pos i ∧ IU222FO.Positive M (nativeSites A)
      (Chart.Loss M (nativeSites A) (nativeBases A) (graphMap M R) i.v) := by
  let I := nativeSites A
  let a := nativeBases A
  let H := graphMap M R
  have cnt : IU222FO.CountableIn M I := ⟨nativeNumbering A,native_numbered A⟩
  obtain ⟨L,_,_,k⟩ := Chart.constantFamily ad cnt (graph_finite g) a
  have w := numbered_typical_to_full ad (native_numbered A)
    (P:=fun t => IU222FO.family M I a H t = L)
    (fun v => (IU222FO.d_family (V.const _) (V.const _) (V.const _)
      (IU221FO.sampleD v _ _)).eq (V.const _)) k
  have old : M.mem M.empty L := by
    obtain ⟨r,z,t⟩ := inhabit (meet w h)
    obtain ⟨b,hb⟩ := draw_exists A r
    obtain ⟨c,hc⟩ := image_exists f hb
    obtain ⟨y,hy,d⟩ := t b hb c hc
    obtain ⟨x,hx⟩ := hc.1 _ hy.1
    have l := (e _ hb.1 hb.rows _ hc _).mpr ⟨y,hy,hx⟩
    rw [hx] at d
    change IU222FO.family M I a H (stripeDraw A r) = L at z
    rw [← z,IU222FO.family_spec]
    refine ⟨degree x,?_,d.symm.trans (IU222FO.exact_unique
      (rootsExact hb x) (IU222FO.support_spec _ _ _ _ _))⟩
    change M.mem (degree x) (read M (graphMap M R)
      (IU222FO.draw M (nativeSites A) (nativeBases A) (stripeDraw A r)))
    rw [sameDraw hb,graph_read g hb.1 hb.rows]; exact l
  rcases Chart.omit_or_constant (a:=a) ad A (graph_finite g)
    (k.imp fun _ _ u => u.symm ▸ old) with ⟨x,o⟩|⟨j,hj,hL⟩
  · have full := numbered_typical_to_full ad (native_numbered A)
      (P:=fun z => M.mem (degree x) (IU222FO.Output M I a H z))
      (fun u => (V.const _).mem ((V.const _).rd (IU222FO.d_draw
        (V.const _) (V.const _) (IU221FO.sampleD u _ _)))) o
    obtain ⟨r,m,l⟩ := inhabit (meet full (forbid p q x))
    obtain ⟨b,hb⟩ := draw_exists A r
    obtain ⟨c,hc⟩ := image_exists f hb
    change M.mem (degree x) (read M (graphMap M R)
      (IU222FO.draw M (nativeSites A) (nativeBases A) (stripeDraw A r))) at m
    rw [sameDraw hb,graph_read g hb.1 hb.rows,e _ hb.1 hb.rows _ hc] at m
    obtain ⟨y,hy,z⟩ := m
    exact (l _ hb _ hc y hy z).elim
  obtain ⟨ok,t⟩ := (native_sites_spec A j).mp hj
  let i : N M := ⟨j,ok⟩
  have e' : asN M j = i := asN_v i
  exact ⟨i,e' ▸ t,hL⟩

/-- The unary graph literally reads this block of F at every pasted
input degree, even outside of the conull set used by the argument. -/
def BlockSlice (A B : ListCode M) (F : M.obj) (q i : N M) (r Q : M.obj) :=
  ∀ x : Real M,
    let a := IU222FO.pasteDegree M (nativeSites A) (nativeBases A) r i.v (degree x)
    (∃ b, Image A B F a b) ∧ ∀ b, Image A B F a b →
      ∀ t, M.mem t (read M Q (degree x)) ↔ Appears B q b t

theorem section_block {R Q r : M.obj} (f : Arrow A B F)
    (g : FiniteOutput A R) (e : ReadsBlock A B F q R)
    (v : ∀ x : Real M, read M Q (degree x) = read M (graphMap M R)
      (IU222FO.pasteDegree M (nativeSites A) (nativeBases A) r i.v (degree x))) :
    BlockSlice A B F q i r Q := by
  intro x a
  have z : IU222FO.DegreesAt M (nativeSites A) a :=
    IU222FO.paste_degrees _ _ _ _ _ _
  have w : Rows A a := fun j hj =>
    (z.2 j.v (native_site_mem A j hj)).imp fun _ h => h.symm
  have k := (native_exact_iff _ _).mp z.1
  refine ⟨f.typed _ w,fun b hb t => ?_⟩
  rw [v]
  exact (graph_read g k w t).trans (e _ k w _ hb t)

/-- A specific frozen-section obstruction, indexed by a source position
and a target block. There is no need for a family of chosen unary graphs. -/
def Obstruction (A B : ListCode M) (F : M.obj) (q i : N M) :=
  Blank A B F q ∧
  IU222FO.Typical M (IU222FO.erase M (nativeSites A) i.v) (fun r =>
    ∃ Q, IU222FO.unary M Q ∧ BlockSlice A B F q i r Q ∧
      IU222FO.Typical M (IU222FO.single M i.v)
        (Chart.Escapes M Q (A.baseAt (lo i)) i.v))

theorem blank_obstruction (ad : AD M) (f : Arrow A B F) (p : Pushes A B F)
    (hq : Has B.dom q) (k : Blank A B F q) :
    ∃ i, A.Pos i ∧ Obstruction A B F q i := by
  obtain ⟨R,g,e⟩ := relation f hq
  obtain ⟨i,hi,h⟩ := blank_loss ad f p k g e
  have t := Chart.frozen_loss ad ⟨nativeNumbering A,native_numbered A⟩
    (graph_finite g) (native_site_mem A i hi) h
  refine ⟨i,hi,k,t.imp ?_⟩
  rintro r _ ⟨Q,b,v,w⟩
  rw [native_base_read A i hi] at w
  exact ⟨Q,b,section_block f g e v,w⟩

end IU225.Necessity
