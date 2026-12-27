import IU881Obstacle

/-! The observation on the original tape takes the name from the first live
piece, in the model's own order. No least element argument in the metatheory
is used on this order. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift IU821FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {r : Γ → Real M}
         {G B : M.obj} {p x : Real M} {n w : N M}

def firstLive (M : Model.{u}) (G B : M.obj) (x : Real M) :=
  minim (fun i => live M G B i x)

theorem firstLive_num (G B : M.obj) (v : RV A r) :
    Num A (fun t => firstLive M G B (r t)) :=
  minD (P := fun t i => live M G B i (r t)) (liveD' G B (Num.norm (V.last A)) v.up)

theorem firstLive_spec (h : ∃ i, live M G B i x) :
    Machine.Smallest (fun i => live M G B i x) (firstLive M G B x) :=
  min_spec (P := fun i => live M G B i x) (fun d => liveD' G B d (RV.const _)) h

def observation (M : Model.{u}) (G B : M.obj) (x : Real M) :=
  if ∃ i, live M G B i x then imageAt M B (firstLive M G B x) x else zeroTape M

theorem observationV (G B : M.obj) (v : RV A r) :
    RV A (fun t => observation M G B (r t)) := by
  unfold RV observation
  simp only [apply_ite Real.v]
  exact V.ite (D.exN (liveD' G B (Num.norm (V.last A)) v.up))
    (imageV B (firstLive_num G B v) v).v (V.const _)

theorem observation_graph (M : Model.{u}) (G B : M.obj) :
    Maps M (M.power M.omega) (M.power M.omega)
      (graphOn M (M.power M.omega) fun t => (observation M G B (view M t)).v) :=
  maps_graph (observationV G B (RV.view (V.root M))).v
    (fun _ _ => (M.power_spec _ _).mpr (Real.sub _))

theorem observation_first (h : Machine.Smallest (fun i => live M G B i x) n) :
    observation M G B x = imageAt M B n x := by
  have e : ∃ i, live M G B i x := ⟨n,h.1⟩
  have a : firstLive M G B x = n := (firstLive_spec e).eq h
  rw [observation,ite_eq_left e,a]

theorem observation_conull (e : obstructs p G B) :
    Fair M fun x => live M G B (firstLive M G B x) x ∧
      observation M G B x = imageAt M B (firstLive M G B x) x :=
  e.1.mono fun _ h => ⟨(firstLive_spec h).1,observation_first (firstLive_spec h)⟩

theorem observation_degree (e : obstructs p G B) (a : live M G B n x) :
    degree (observation M G B x) = degree (imageAt M B n x) := by
  have h := firstLive_spec (G:=G) (B:=B) (x:=x) ⟨n,a⟩
  rw [observation_first h]
  exact e.2.2.1 _ _ _ _ h.1 a rfl

def onPiece (M : Model.{u}) (G B : M.obj) (w i : N M) (x : Real M) :=
  live M G B i x ∧ InCyl (imageAt M B i x) w

theorem onPieceD (G B : M.obj) {i j : Γ → N M} (a : Num A i) (b : Num A j) (v : RV A r) :
    D A (fun t => onPiece M G B (i t) (j t) (r t)) :=
  (liveD' G B b v).and (inCylD (imageV B b v) a)

theorem onPiece_cylinders (e : obstructs p G B) (w i : N M) :
    ∃ l, ∀ x y, live M G B i x → live M G B i y → InCyl y (Cyl x l) →
      (onPiece M G B w i x ↔ onPiece M G B w i y) := by
  obtain ⟨l,d⟩ := e.2.1 i (lo w)
  refine ⟨l,fun x y a b h => ?_⟩
  have u := d x y a b (agreeCyl h)
  exact ⟨fun t => ⟨b,t.2.transfer u⟩, fun t => ⟨a,t.2.transfer (fun j k => (u j k).symm)⟩⟩

theorem onPiece_closed (e : obstructs p G B) (w i : N M) :
    Overt (fun x => ¬ onPiece M G B w i x) := by
  intro x a
  by_cases b : live M G B i x
  · obtain ⟨l,d⟩ := onPiece_cylinders e w i
    refine ⟨l,fun y h t => a ((d x y b t.1 ?_).mpr t)⟩
    exact (own x l).transfer (by rwa [Cyl,lo_tab])
  obtain ⟨l,d⟩ := outside_open _ _ _ _ x b
  exact ⟨l,fun y h t => d y h t.1⟩

theorem observation_word (M : Model.{u}) (G B : M.obj) (w : N M) (x : Real M) :
    InCyl (observation M G B x) w ↔
      ((∃ i, onPiece M G B w i x ∧ ¬ ∃ j, j < i ∧ live M G B j x) ∨
       (InCyl (zeroTape M) w ∧ ¬ ∃ j, live M G B j x)) := by
  constructor
  · intro a
    by_cases h : ∃ j, live M G B j x
    · have b := firstLive_spec h
      rw [observation_first b] at a
      exact .inl ⟨_,⟨b.1,a⟩,fun ⟨j,l,k⟩ => b.2 j l k⟩
    exact .inr ⟨by rwa [observation,ite_eq_right h] at a,h⟩
  · rintro (⟨i,⟨a,b⟩,c⟩|⟨a,b⟩)
    · have t : Machine.Smallest (fun j => live M G B j x) i :=
        ⟨a,fun j l k => c ⟨j,l,k⟩⟩
      rwa [observation_first t]
    rwa [observation,ite_eq_right b]

end IU881.Freeze
