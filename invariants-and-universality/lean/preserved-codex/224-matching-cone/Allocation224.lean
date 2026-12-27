import Equivariant224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
variable {E o y F : M.obj}
open IU224 (Action Preserves Layout UF Witness orbits out)
variable {i j t v s w p q h B C : M.obj}

variable {A₀ D Δ : M.obj}

def carrier (M : Model.{u}) (I J p : M.obj) :=
  IU224.onSet M I fun i => ∃ j, M.mem j J ∧ M.mem i (read M p j)

def markedSet (M : Model.{u}) (J p : M.obj) := diff M J (Unmarked M J p)

def assignment (M : Model.{u}) (I J p : M.obj) :=
  array M (carrier M I J p) fun i => pick M.empty fun j => M.mem j J ∧ M.mem i (read M p j)

theorem carrier_mem (i : M.obj) :
    M.mem i (carrier M I J p) ↔ M.mem i I ∧ ∃ j, M.mem j J ∧ M.mem i (read M p j) :=
  IU224.on_iff I (p:=fun i => ∃ j, M.mem j J ∧ M.mem i (read M p j)) (by fo) _

theorem delta_at (pr : ProperPattern M I a J b p) (hj : M.mem j J)
    (hi : M.mem i (read M p j)) :
    M.mem i (carrier M I J p) ∧ read M (assignment M I J p) i = j ∧ M.mem j (markedSet M J p) := by
  have c := (carrier_mem _).mpr ⟨(pr _ hj).1.1 i hi,j,hj,hi⟩
  refine ⟨c,?_,(diff_spec _ _ _ _).mpr ⟨hj,fun e => M.empty_spec _ (((unmarked_mem _).mp e).2 ▸ hi)⟩⟩
  unfold assignment
  have v : V (base M) (fun x => pick M.empty fun y => M.mem y J ∧ M.mem x (read M p y)) := by
    apply V.pick; exact V.const _; fo
  rw [array_read (array_spec v) c]
  exact pick_spec (p:=fun y => M.mem y J ∧ M.mem i (read M p y)) ⟨hj,hi⟩ fun k e =>
    byContradiction fun ne => (pr _ e.1).2.1 _ hj ne _ e.2 hi

def Allocation (M : Model.{u}) (I G J H A₀ K Δ : M.obj) :=
  M.sub A₀ I ∧ M.sub K J ∧ IU224.Maps M A₀ K Δ ∧
  (∀ j, M.mem j K → (∃ i, M.mem i A₀ ∧ read M Δ i = j) ∧
    ∃ F, FiniteIn M F ∧ ∀ i, M.mem i F ↔ M.mem i A₀ ∧ read M Δ i = j) ∧
  (∀ g, M.mem g G → ∀ i, M.mem i I → (M.mem i A₀ ↔ M.mem (read M g i) A₀)) ∧
  ∀ g, M.mem g G → ∃ h, M.mem h H ∧ Pointwise M (diff M J K) h ∧
    ∀ i, M.mem i A₀ → read M Δ (read M g i) = read M h (read M Δ i)

theorem old_mask (J p : M.obj) :
    diff M J (markedSet M J p) = Unmarked M J p := by
  apply M.ext
  intro j; rw [diff_spec,markedSet,diff_spec]
  exact ⟨fun u => byContradiction (fun h => u.2 ⟨u.1,h⟩),fun a => ⟨old_sub p _ a,fun h => h.2 a⟩⟩

theorem allocate (act : Action M J H) (pr : ProperPattern M I a J b p)
    (sym : Symmetry M I G J H p) :
    let A₀ := carrier M I J p
    let K := markedSet M J p
    let Δ := assignment M I J p
    Allocation M I G J H A₀ K Δ ∧
      ∀ i, M.mem i A₀ → Common M b (read M Δ i) (IU222FO.row M a i) := by
  let A₀ := carrier M I J p
  let K := markedSet M J p
  let Δ := assignment M I J p
  have a₀ : M.sub A₀ I := fun _ h => ((carrier_mem _).mp h).1
  have s : M.sub K J := fun _ h => ((diff_spec _ _ _ _).mp h).1
  have take (i) (hi : M.mem i A₀) : M.mem (read M Δ i) K ∧ M.mem i (read M p (read M Δ i)) := by
    obtain ⟨_,j,hj,m⟩ := (carrier_mem _).mp hi
    obtain ⟨_,u,v⟩ := delta_at pr hj m
    unfold Δ; rw [u]; exact ⟨v,m⟩
  refine ⟨⟨a₀,s,⟨fun i h => (take _ h).1,?_⟩,?_,?_,?_⟩,
    fun i hi => (pr _ (s _ (take _ hi).1)).2.2 i (take _ hi).2⟩
  · intro x
    have v : V (base M) (fun i => pick M.empty fun j => M.mem j J ∧ M.mem i (read M p j)) := by
      apply V.pick; exact V.const _; fo
    exact (array_spec (I:=A₀) v x).trans (exists_congr fun i => and_congr_right fun hi => by
      unfold assignment; rw [array_read (array_spec v) hi])
  · intro j hj
    have m := s _ hj
    have ne : ∃ i, M.mem i (read M p j) := by
      apply byContradiction; intro h
      apply ((diff_spec _ _ _ _).mp hj).2
      exact (unmarked_mem _).mpr ⟨m,M.ext _ _ fun i =>
        iff_of_false (fun a => h ⟨i,a⟩) (M.empty_spec _)⟩
    obtain ⟨i,h⟩ := ne
    refine ⟨⟨i,(delta_at pr m h).1,(delta_at pr m h).2.1⟩,_,(pr _ m).1.2,fun i =>
      ⟨fun e => ⟨(delta_at pr m e).1,(delta_at pr m e).2.1⟩,?_⟩⟩
    rintro ⟨hi,rfl⟩; exact (take _ hi).2
  · intro g hg i hi
    obtain ⟨h,hh,_,e⟩ := sym g hg
    constructor
    · intro u
      have l := s _ (take i u).1
      exact (delta_at pr ((act.maps h hh).1 _ l) ((e _ l _ hi).mp (take _ u).2)).1
    intro u
    have l := s _ (take _ u).1
    obtain ⟨k,hk,w⟩ := act.inv _ hh
    have t := (act.maps _ hk).1 _ l
    apply (delta_at pr t (i:=i) ?_).1
    apply (e _ t i hi).mpr
    rw [(w _ l).1]; exact (take _ u).2
  intro g hg
  obtain ⟨h,hh,v,e⟩ := sym g hg
  refine ⟨h,hh,by rw [old_mask]; exact v,fun i hi => ?_⟩
  have l := s _ (take i hi).1
  exact (delta_at pr ((act.maps h hh).1 _ l) ((e _ l i (a₀ i hi)).mp (take _ hi).2)).2.1

end Joined224
