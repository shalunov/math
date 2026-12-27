import J223Tape
import IU221Product
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Path
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO hiding Same
variable {p q e R : M.obj}

theorem unwind (x : Real M) : flatten M (sample M.omega (ident M) x) = x := by
  apply Real.by_bit
  intro i
  rw [flatten_bit,sample_bit (lo i).ok,serial,ident_at (lo i).ok,asN_v,unpair_all]

def Reps (M : Model.{u}) (I J p e a H : M.obj) (x y : Real M) :=
  ∀ j, M.mem j J →
    degree (stripe y (slot M e j)) = Output M I a (read M H j) (sample I p x)

theorem repsD {x y : Γ → Real M} (I J p e a H : M.obj) (h : RV A x) (k : RV A y) :
    D A (fun t => Reps M I J p e a H (x t) (y t)) := by
  unfold Reps Output slot
  have r := sampleD h I p
  repeat' first | with_reducible apply stripeD | cp223step
  all_goals first | exact k.up | exact r.up

/-- Choose one internal real coding the entire family of representatives
at a given input. This uses internal AD even for the pointwise choice. -/
theorem reps_total (ad : AD M) (f : Family M I J H) (he : Emb M J e)
    (p a : M.obj) (x : Real M) : ∃ y, Reps M I J p e a H x y := by
  let B := fun i y => ∀ j, M.mem j J → slot M e j = i →
    degree y = Output M I a (read M H j) (sample I p x)
  have d : IU821FO.ChoiceDef M B := by
    intro Γ A i y u v
    unfold B slot Output
    cp223
    all_goals exact v.up
  have q (i : N M) : ∃ y, B i y := by
    by_cases v : ∃ j, M.mem j J ∧ slot M e j = i
    · obtain ⟨j,hj,rfl⟩ := v
      obtain ⟨z,hz⟩ := f j hj _ (draw_degrees M I a (sample I p x))
      refine ⟨z,?_⟩
      intro k hk b
      obtain rfl := slot_inj he hk hj b
      exact hz
    exact ⟨x,fun j hj b => (v ⟨j,hj,b⟩).elim⟩
  obtain ⟨T,t⟩ := IU821FO.real_choice ad d q
  let h := fun j => IU821FO.entry M T (slot M e j)
  have u : RV (base M) h := IU821FO.entryD (V.const T) (by unfold slot; fo)
  obtain ⟨y,v⟩ := sample_onto (show Numbered M J e from he) (rows_rowsOf u)
  refine ⟨y,?_⟩
  intro j hj
  change degree (stripe y (serial M e j)) = _
  rw [← sample_at hj,v,row_rowsOf u hj]
  exact t _ _ hj rfl

def Selector (M : Model.{u}) (I J p e a H G : M.obj) :=
  ∃ C E : Real M, IU821FO.Borel G C ∧ IU821FO.Small E ∧
    ∀ x y : Real M, ¬ IU821FO.AllOpen E x → IU821FO.Rel G x y →
      Reps M I J p e a H x y

theorem selector (ad : AD M) (f : Family M I J H) (he : Emb M J e)
    (p a : M.obj) : ∃ G, Selector M I J p e a H G := by
  let D₀ := fun z => ∃ x y : Real M, z = M.ordered x.v y.v ∧ Reps M I J p e a H x y
  have d : D (base M) D₀ := by
    unfold D₀
    repeat' first | with_reducible apply repsD | cp223step
  obtain ⟨R,r⟩ := sep (M.power (M.power (M.power M.omega))) d
  have k : IU821FO.Typed M R := by
    intro z hz
    obtain ⟨x,y,b,_⟩ := ((r z).mp hz).2
    exact ⟨x,y,b⟩
  have l : IU821FO.Total M R := by
    intro x
    obtain ⟨y,b⟩ := reps_total ad f he p a x
    exact ⟨y,(r _).mpr ⟨IU821FO.pair_bound ((M.power_spec _ _).mpr x.sub)
      ((M.power_spec _ _).mpr y.sub),x,y,rfl,b⟩⟩
  obtain ⟨G,C,E,b,s,y⟩ := (IU821FO.printed_local_selection_821 M ad R k l).1
  refine ⟨G,C,E,b,s,?_⟩
  intro x z h u
  obtain ⟨x',z',eq,v⟩ := ((r _).mp (y x z h u)).2
  obtain ⟨a,c⟩ := op_inj (M:=M) eq
  rwa [Real.ext a,Real.ext c]

end IU223FO.Path
