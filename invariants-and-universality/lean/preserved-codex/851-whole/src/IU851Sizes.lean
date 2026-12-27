import IU851ProbTransfer
import IU844Power
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000


attribute [local instance] IU845.Join.same

def width (n : N M) : N M := iter 1 (fun _ j => plus j j) n

theorem widthStep (M : Model.{u}) : Step (fun _ j : N M => plus j j) :=
  fun _ k => k.add k

theorem width_zero (M : Model.{u}) : width (0 : N M) = 1 := iter_zero _ (widthStep M)
theorem width_next (n : N M) : width (S n) = plus (width n) (width n) :=
  iter_succ _ (widthStep M) _

theorem numWidth {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} (a : Num A i) :
    Num A (fun t => width (i t)) :=
  Num.iter (s:=fun _ _ k => plus k k) (Num.const 1) a
    ((Num.norm (V.last _)).add (Num.norm (V.last _)))

theorem varyPower {Γ : Type u} {A : Ctx M Γ} {i : Γ → M.obj} (a : V A i) :
    V A (fun t => M.power (i t)) := by
  apply V.spec (r:=fun t E => ∀ r, M.mem r E ↔ M.sub r (i t))
  · apply D.all
    apply D.iff ((V.last _).mem (V.last _).up)
    apply D.all
    exact ((V.last _).mem (V.last _).up).imp ((V.last _).mem a.up.up.up)
  intro t E
  exact ⟨fun e => M.ext _ _ fun z => (e z).trans (M.power_spec _ _).symm,
    by rintro rfl;exact M.power_spec _⟩

def arithmetic (M : Model.{u}) : IU844.Arithmetic M.obj :=
  ⟨M.omega,M.empty,(1 : N M).v,IU845.Join.sameZF (host M),sameOmega M,M.empty_spec,
    succ845 (0 : N M).v⟩

theorem width_power (n : N M) : IU845.Equinum (M.power n.v) (width n).v := by
  apply D.ind (r:=fun i => IU845.Equinum (M.power i.v) (width i).v) _ _ _ n
  · apply predD (P:=fun v : Fin 2 → M.obj => IU845.Equinum (v 0) (v 1))
      (IU845.dEquinum (IU845.atomVar 0) (IU845.atomVar 1))
      (fun x => ![M.power (asN M x).v,(width (asN M x)).v])
    intro k
    refine Fin.cases ?_ (fun l => ?_) k
    · exact varyPower (Num.norm (V.root M)).v
    rw [Subsingleton.elim l 0]
    exact (numWidth (Num.norm (V.root M))).v
  · rw [width_zero]
    apply IU845.Equinum.sym _ (host M)
    apply IU845.Join.equip.mpr
    apply IU844.Size.singleton (A:=arithmetic M) M.empty
    intro a
    exact (M.power_spec M.empty a).trans ⟨fun h => empty_eq (fun x e => M.empty_spec x (h _ e)),
      fun e => e.symm ▸ empty_sub _⟩
  intro i h
  rw [width_next]
  let k : IU844.Num (arithmetic M) := ⟨(width i).v,(width i).ok⟩
  have s : IU844.Size (M.power i.v) k := IU845.Join.equip.mp (h.sym (host M))
  have t := s.powStep (M.power_spec i.v) (M.power_spec (S i).v) (show ¬ M.mem i.v i.v from ir i)
    (succ845 i.v)
  have a := (IU845.Join.add (w:=M.omega) (k+k).mem).mpr (IU844.Num.add k k)
  have e : (k+k).val = (plus (width i) (width i)).v :=
    a.unique (host M) (sameOmega M) (plus_card _ _)
  rw [←e]
  exact (IU845.Join.equip.mpr t).sym (host M)

theorem width_pos (n : N M) : width n ≠ 0 := by
  obtain ⟨_,g,_⟩ := width_power n
  obtain ⟨y,e⟩ := IU845.Graph.get g ((M.power_spec n.v M.empty).mpr (empty_sub _))
  have h : M.mem y (width n).v := (IU845.Graph.pair g e).2
  intro z
  rw [z] at h
  exact M.empty_spec _ h

end IU851.Join
