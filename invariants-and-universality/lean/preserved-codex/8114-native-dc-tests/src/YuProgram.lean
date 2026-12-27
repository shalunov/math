import YuRelation

/-! Numerical access to a degree class and least successful program.
The output is recovered from finite evaluations relative to h. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114.Program
universe u
variable {M : Model.{u}}
open Classical Finite
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M}

theorem evalD (b : RV A x) (p : Num A i) (n : Num A j) (v : Num A k) :
    D A (fun z => Out (x z) (i z) (j z) (k z)) := by
  apply D.exN
  let t := Num.norm (V.last A)
  exact (validD b.up t).and (rowD t p.up n.up v.up)

theorem implementsD (b : RV A x) (p : Num A i) (u : RV A y) :
    D A (fun z => Implements (x z) (i z) (bit (y z))) := by
  apply D.allN; apply D.allN
  let n := (Num.norm (V.last A)).up
  let w := Num.norm (V.last A.up)
  exact (evalD b.up.up p.up.up n w).iff ((bitD u.up.up n).eq w)

def readout (h : Real M) (p : N M) := tape (fun n => if Out h p n 1 then 1 else 0)

theorem readoutD (b : RV A x) (p : Num A i) :
    RV A (fun z => readout (x z) (i z)) := by
  apply FnV.tape
  exact Num.cond (evalD b.up p.up (Num.norm (V.last _)) (Num.const _)) (Num.const _) (Num.const _)

theorem readout_exact {h r : Real M} {p : N M} (u : Implements h p (bit r)) :
    readout h p = r := by
  have d : Inside (fun i => if Out h p i 1 then (1 : N M) else 0) :=
    graph_exists (Num.cond (evalD (RV.const h) (Num.const p) (Num.norm (V.root M))
      (Num.const _)) (Num.const _) (Num.const _))
  apply Real.by_bit
  intro i
  rw [readout,d.bit_tape,u,bit_one]
  exact bit_bool r i

theorem enumerates_degree (h : Real M) :
    ∃ G : M.obj, (∀ z, M.mem z G ↔ ∃ p : N M, z = M.ordered p.v (readout h p).v) ∧
      ∀ r : Real M, degree h = degree r → ∃ p : N M, M.mem (M.ordered p.v r.v) G := by
  let n := Num.norm (V.root M)
  obtain ⟨G,u⟩ := replace M.omega (n.v.ord (readoutD (RV.const h) n).v)
  have e (z) : M.mem z G ↔ ∃ p : N M, z = M.ordered p.v (readout h p).v := by
    rw [u]
    constructor
    · rintro ⟨a,l,rfl⟩
      exact ⟨asN M a,rfl⟩
    rintro ⟨p,rfl⟩
    exact ⟨p.v,p.ok,by rw [asN_v]⟩
  refine ⟨G,e,fun r g => ?_⟩
  obtain ⟨p,v⟩ := Finite.compile ((degree_eq h r).mp g).2
  exact ⟨p,(e _).mpr ⟨p,by rw [readout_exact v]⟩⟩

def Passes (a h : Real M) (p : N M) :=
  Implements h p (bit (readout h p)) ∧ degree h = degree (readout h p) ∧
  MartinLof a (readout h p)

theorem passesD (a : RV A x) (h : RV A y) (p : Num A i) :
    D A (fun z => Passes (x z) (y z) (i z)) :=
  let r := readoutD h p
  (implementsD h p r).and (((V.degree h).eq (V.degree r)).and (mlD a r))

def index (a h : Real M) := minim (Passes a h)
def first (a h : Real M) := readout h (index a h)

theorem firstD (a : RV A x) (h : RV A y) :
    RV A (fun z => first (x z) (y z)) :=
  readoutD h (minD (P:=fun z => Passes (x z) (y z))
    (passesD a.up h.up (Num.norm (V.last _))))

theorem least_program (a h : Real M) :
    (∃ r : Real M, degree h = degree r ∧ MartinLof a r) ↔
      Implements h (index a h) (bit (first a h)) ∧
      degree h = degree (first a h) ∧ MartinLof a (first a h) ∧
      ∀ i, i < index a h → ¬Passes a h i := by
  constructor
  · rintro ⟨r,d,u⟩
    obtain ⟨p,b⟩ := Finite.compile ((degree_eq h r).mp d).2
    have t : Passes a h p := by
      rw [Passes,readout_exact b]
      exact ⟨b,d,u⟩
    have e := min_spec (P:=Passes a h) (fun n => passesD (RV.const _) (RV.const _) n) ⟨p,t⟩
    exact ⟨e.1.1,e.1.2.1,e.1.2.2,e.2⟩
  exact fun t => ⟨_,t.2.1,t.2.2.1⟩

end IU8114.Program
