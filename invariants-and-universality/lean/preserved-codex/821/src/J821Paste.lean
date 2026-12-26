import J821Residual
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

variable {G H R : M.obj} {a y : Real M}

theorem conull_bank (ad : AD M) (t : ∀ i, Thin (Residual M G) i) :
    ∃ E : Real M, Small E ∧ ∀ a, Residual M G a → AllOpen E a := by
  have d : ChoiceDef M (fun _ => Residual M G) := fun _ v => residualR M G v
  obtain ⟨H,h⟩ := real_choice (P:=fun i => Cost (Residual M G) i) ad
    (fun i v => costD (F:=fun _ => Residual M G) d i i v) t
  let u := Num.norm (V.root M)
  obtain ⟨E,e⟩ := mark_set (fun i w => Mark (entry M H i) i w)
    (markD (entryD (V.const _) u.lo) u.lo u.hi)
  refine ⟨E,(small_iff _).mpr ?_,fun x r i => ?_⟩
  · intro i n
    have v : Hit E i n = Hit (entry M H i) i n := by
      funext w; simp only [Hit,e]
    rw [charge,v]
    exact (bound_iff _ _).mp (h i).1 n
  · obtain ⟨w,v,c⟩ := (h i).2 _ r
    exact ⟨w,(e _ _).mpr v,c⟩

theorem choose_bits (ad : AD M) (g : ∀ i, Works R (entry M G i)) :
    ∃ H : M.obj, ∀ i, Piece R (entry M G i) (entry M H i) :=
  real_choice (P:=fun i => Piece R (entry M G i)) ad
    (fun t x => pieceD (V.const _) (entryD (V.const _) t) x) g

def PieceTest (M : Model.{u}) (G H : M.obj) (i j k : N M) (a : Real M) :=
  OpenAt (entry M H j) i a ∧ ¬ stage (entry M G j) 0 k a ∧ (k < j → Env M G k a)
def PieceRow (M : Model.{u}) (G H : M.obj) (u : N M) :=
  PieceTest M G H (lo u) (lo (hi u)) (hi (hi u))

theorem rowsD (M : Model.{u}) (G H : M.obj) : ChoiceDef M (PieceRow M G H) := by
  intro Γ A u x t v
  let j := t.hi.lo
  let k := t.hi.hi
  exact (openD (entryD (V.const _) j) t.lo v).and
    ((stageD (entryD (V.const _) j) (Num.const _) k v).neg.and
      ((k.lt j).imp (envD G k v)))
theorem rowsO (M : Model.{u}) (G H : M.obj) (u : N M) : Overt (PieceRow M G H u) := by
  unfold PieceRow PieceTest
  apply (openO _ _).both
  apply (stageL _ _ _).neg.overt.both
  intro a d
  by_cases p : hi (hi u) < lo (hi u)
  · obtain ⟨n,r⟩ := openO _ _ a (d p)
    exact ⟨n,fun b e _ => r b e⟩
  exact ⟨0,fun _ _ h => (p h).elim⟩

def Active (M : Model.{u}) (G : M.obj) (a : Real M) (j : N M) :=
  ¬ Env M G j a ∧ ∀ k, k < j → Env M G k a
theorem active_exists (t : ¬Residual M G a) : ∃ j, Active M G a j := by
  obtain ⟨j,v,d⟩ := Machine.least (P:=fun j => ¬Env M G j a)
    (envD G (Num.norm (V.root _)) (RV.const _)).neg (by
      apply Classical.byContradiction
      intro h
      exact t (fun i => not_not.mp (fun r => h ⟨i,r⟩)))
  exact ⟨j,v,fun k l => not_not.mp (d k l)⟩
theorem active_unique {i j : N M} (p : Active M G a i) (q : Active M G a j) : i = j :=
  anti ((total _ _).resolve_right (fun h => q.1 (p.2 _ h)))
    ((total _ _).resolve_right (fun h => p.1 (q.2 _ h)))

theorem paste (M : Model.{u}) (G H : M.obj) :
    ∃ C : Real M, ∀ a y, Reads C a y → ∀ i,
      bit y i = 1 ↔ ∃ j, Active M G a j ∧ OpenAt (entry M H j) i a := by
  obtain ⟨C,r⟩ := open_code (rowsD M G H) (rowsO M G H)
  have e (a i j k) : OpenAt C (cp i (cp j k)) a ↔ PieceTest M G H i j k a := by
    rw [r,PieceRow,lo_cp,hi_cp,lo_cp,hi_cp]
  refine ⟨C,fun a y v i => ?_⟩
  rw [v]
  constructor
  · rintro ⟨j,g⟩
    have t (k) := (e a i j k).mp (g k)
    refine ⟨j,⟨?_,fun k => (t k).2.2⟩,(t 0).1⟩
    intro h
    obtain ⟨k,d⟩ := (covered _ _ _).mp h
    exact (t k).2.1 d
  · rintro ⟨j,p,u⟩
    exact ⟨j,fun k => (e _ _ _ _).mpr ⟨u,fun v => p.1 (stage_open _ v),p.2 _⟩⟩

/-- The measure readout for exactly IU823FO.Model and IU823FO.Real.
All codes are single objects of that model. -/
theorem printed_local_selection_measure_821 (M : Model.{u}) (ad : AD M) (R : M.obj)
    (_typed : Typed M R) (total : Total M R) : MeasurePart M R := by
  obtain ⟨G,g⟩ := best_pieces ad R
  obtain ⟨E,e,t⟩ := conull_bank ad (thin_residual ad total g)
  obtain ⟨H,h⟩ := choose_bits ad (fun i => (g i).1)
  obtain ⟨C,r⟩ := paste M G H
  obtain ⟨A,z⟩ := graph_of_code C
  refine ⟨A,C,E,z,e,fun a y u q => ?_⟩
  obtain ⟨j,v⟩ := active_exists (fun w => u (t a w))
  obtain ⟨b,p,l⟩ := h j a v.1
  have m : y = b := by
    apply ext_one
    intro i
    rw [r _ _ ((read_rel z.1).mp q),l]
    constructor
    · rintro ⟨k,d,x⟩
      rwa [active_unique v d]
    exact fun x => ⟨j,v,x⟩
  rw [m]; exact p
#print axioms printed_local_selection_measure_821
end IU821FO
