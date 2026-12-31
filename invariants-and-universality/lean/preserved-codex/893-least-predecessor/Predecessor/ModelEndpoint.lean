import Predecessor.ModelReadout

/-! Definability of the least predecessor function on degree objects.
Only the cutoff and the extension degree are arguments. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal.Shifted (AE NearFull dense_cylinder random_ae)
open FirstJump.Prescribed.Internal (OneGeneric)
noncomputable section
namespace LeastPred.Internal
open Classical Computes
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A G R Z X Y : Real M} {i j k e w : N M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800

variable {a x y : Γ → M.obj}

theorem belowD (h : V C x) (k : V C y) : D C (fun t => Below (M:=M) (x t) (y t)) := by
  apply D.exR
  apply D.exR
  let p := (RV.view (V.last C)).up
  let q := RV.view (V.last C.up)
  exact ((V.degree p).eq h.up.up).and (((V.degree q).eq k.up.up).and (D.TLe p q))

theorem baseD (b : V C a) (h : V C x) (k : V C y) :
    D C (fun t => Base (M:=M) (a t) (x t) (y t)) := by
  apply D.and (belowD b k)
  apply D.exR
  apply D.exR
  let p := (RV.view (V.last C)).up
  let q := RV.view (V.last C.up)
  exact ((V.degree p).eq k.up.up).and ((mlD p q).and ((V.degree (p.join q)).eq h.up.up))

theorem leastD (b : V C a) (h : V C x) (k : V C y) :
    D C (fun t => Least (M:=M) (a t) (x t) (y t)) := by
  apply D.and (baseD b h k)
  apply D.all
  exact (baseD b.up h.up (V.last C)).imp (belowD k.up (V.last C))

def reader (a x : M.obj) : M.obj := pick a (Least (M:=M) a x)

theorem readerD (b : V C a) (h : V C x) : V C (fun t => reader (M:=M) (a t) (x t)) :=
  b.pick (r:=fun t z => Least (M:=M) (a t) (x t) z) (leastD b.up h.up (V.last C))

theorem reader_exact {a x y : M.obj} (h : Least (M:=M) a x y) :
    reader (M:=M) a x = y :=
  pick_spec h fun _ p => least_unique p h

theorem reader_graph (a : M.obj) :
    Field (M:=M) (fun z => reader (M:=M) a (degree z)) := by
  let v := RV.view (V.root M)
  obtain ⟨H,t⟩ := replace (M.power M.omega)
    ((V.root M).ord (readerD (V.const a) (V.degree v)))
  refine ⟨H,fun z => (t _).trans ⟨?_,?_⟩⟩
  · rintro ⟨i,l,rfl⟩
    let r : Real M := ⟨i,(M.power_spec _ _).mp l⟩
    exact ⟨r,by change M.ordered r.v (reader (M:=M) a (degree (view M r.v))) = _;rw [view_eq]⟩
  rintro ⟨r,rfl⟩
  exact ⟨r.v,(M.power_spec _ _).mpr r.sub,by rw [view_eq]⟩

/-- The exact universal claim is equivalent to excluding localized
program failures. The program, sample cylinder and G are fixed together. -/
theorem strong_iff (ad : AD M) (A : Real M) :
    (∀ G, OneGeneric A G → AE (fun R => Recovers A G R ∧
       Least (M:=M) (degree A) (degree (input A G R)) (degree (join A G)))) ↔
    ¬∃ G e w, OneGeneric A G ∧ NearFull (failure A G e) w := by
  constructor
  · rintro h ⟨G,e,w,g,d⟩
    have t := (ae_recovers_iff ad A G).mp
      ((h G g).mono (fun _ p => p.1)) e (S (S (lo w)))
    have l : Large w RR.Internal.Reading.universeSet := by
      refine ⟨lo w,refl _,RR.Internal.Reading.univL _,?_⟩
      rw [stretch_s,cylinder_mass _ (refl _)]
      intro e
      apply nlt e
      apply tll (next _)
      have q := monoR (pow (lo w)) (Sle.mpr (pow_pos (lo w)))
      rw [ps,p0] at q
      exact q
    exact large_not_thin d (RR.Internal.Reading.univR M) l (t.sub (fun _ z => z.1))
  intro n G g
  apply byContradiction
  intro h
  obtain ⟨e,w,p⟩ := localized_counterexample ad h
  exact n ⟨G,e,w,g,p⟩

def Printed (A : Real M) :=
  (∀ G, OneGeneric A G → AE (Recovers A G)) ∧
    ∃ B : Real M, Dense B ∧ ∀ G, AllOpen B G →
      AE (fun R => Least (M:=M) (degree A) (degree (input A G R)) (degree (join A G)))

theorem localization_iff (ad : AD M) (A : Real M) :
    Printed A ↔ ¬∃ G e w, OneGeneric A G ∧ NearFull (failure A G e) w := by
  rw [← strong_iff ad A]
  constructor
  · exact fun h G g => simultaneous_least (h.1 G g)
  intro h
  obtain ⟨B,u,v⟩ := generic_residual A
  exact ⟨fun G g => (h G g).mono fun _ t => t.1,
    B,u,fun G g => (h G (v G g)).mono fun _ t => t.2⟩

end LeastPred.Internal
