import IU881Neighbor
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

def taggedPrice (l : N M) (m : Nat) (v k : N M) (x : Real M) :=
  raw d m (Cyl x (start l m k)) (neighbor l m v k x) (observes d x)

theorem tag_price_code (l : N M) (m : Nat) (p : Num A i) (q : Num A j) (v : RV A y) :
    V A (fun t => taggedPrice d l m (i t) (j t) (y t)) :=
  lawV d m (V.const _) (cylD v (startV l m q)) (neighborV l m p q v) (observationV _ _ v)

theorem neighbor_congr (l : N M) (m : Nat) (v k : N M)
    (p : TapePrefix M (start l m (S k)) x z) :
    neighbor l m v k x = neighbor l m v k z := by
  apply cyl_eq
  intro i h
  rw [toggled_bit,toggled_bit,toggled,toggled,p _ h]

theorem pair_history (l : N M) (m : Nat) (v k a c : N M) :
    BTest M (fun x => a = Cyl x (start l m k) ∧ c = neighbor l m v k x) := by
  have g : Region M (fun x => a = Cyl x (start l m k) ∧ c = neighbor l m v k x) :=
    fun x => ((Num.const _).eq (cylD x (Num.const _))).and
      ((Num.const _).eq (neighborV l m (Num.const _) (Num.const _) x))
  refine ⟨g,actualBorel_open ⟨fun _ h => ((tapeSet_mem g _).mp h).1,fun x h => ?_⟩⟩
  obtain ⟨u,t⟩ := (tapeSet_real g x).mp h
  refine ⟨start l m (S k),fun y p => (tapeSet_real g y).mpr
    ⟨u.trans (cyl_eq ?_),t.trans (neighbor_congr l m v k p)⟩⟩
  intro j r
  apply p
  rw [start_step]
  exact tll r (leP _ _)

theorem tag_price_unit (ad : AD M) (l : N M) (m : Nat) (v k : N M) :
    UnitRail M (taggedPrice d l m v k) := by
  have t (x : Real M) := raw_unit d ad (k:=start l m k) ⟨x,rfl⟩ (neighbor_child l m v k x)
  refine ⟨⟨fun y => tag_price_code d l m (Num.const _) (Num.const _) y,fun x => (t x).r.cut _,
    fun q => ?_⟩,fun x => (t x).b _⟩
  let P := fun i x => (lo i = Cyl x (start l m k) ∧ hi i = neighbor l m v k x) ∧
    cutHas (raw d m (lo i) (hi i) (observes d x)) q
  have g : tapeSequence M P := fun i x => ((i.lo.eq (cylD x (Num.const _))).and
    (i.hi.eq (neighborV l m (Num.const _) (Num.const _) x))).and
      ((V.const _).mem (lawV d m (V.const _) i.lo i.hi (observationV _ _ x)))
  have y (i) : BTest M (P i) := by
    by_cases r : ∃ x, lo i = Cyl x (start l m k) ∧ hi i = neighbor l m v k x
    · obtain ⟨x,u,w⟩ := r
      apply (pair_history l m v k (lo i) (hi i)).conj
      rw [u,w]
      exact ((t x).tape d).r.has _
    exact (test_const M False).of_iff fun _ => iff_of_false id (fun e => r ⟨_,e.1⟩)
  apply BTest.borel
  apply (test_ex g y).of_iff
  intro x
  constructor
  · rintro ⟨i,⟨a,c⟩,z⟩
    rwa [a,c] at z
  intro p
  refine ⟨cp (Cyl x (start l m k)) (neighbor l m v k x),?_⟩
  simp only [P,lo_cp,hi_cp,true_and]
  exact p

theorem tag_price_tables (ad : AD M) (l : N M) (m : Nat) : tables (taggedPrice d l m) :=
  tables_of (tag_price_code d l m) (fun _ _ => (tag_price_unit d ad l m _ _).r)

end IU881.Freeze.Block
