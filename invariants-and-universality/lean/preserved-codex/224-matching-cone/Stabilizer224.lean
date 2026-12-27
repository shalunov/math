import NormalizeModel224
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

def Pointwise (M : Model.{u}) (K h : M.obj) :=
  ∀ j, M.mem j K → read M h j = j

def induced (M : Model.{u}) (J H L : M.obj) :=
  IU224.onSet M (IU224.space M L L) fun g =>
    ∃ h, M.mem h H ∧ Pointwise M (diff M J L) h ∧ IU224.restrict M L h = g

theorem fixed_moves (act : Action M J H) (s : M.sub L J) (hh : M.mem h H)
    (v : Pointwise M (diff M J L) h) (hj : M.mem j L) : M.mem (read M h j) L := by
  obtain ⟨k,_,e⟩ := act.inv h hh
  have u := s _ hj
  have w := (act.maps _ hh).1 _ u
  apply byContradiction
  intro a
  have l := (e _ w).2
  rw [v _ ((diff_spec _ _ _ _).mpr ⟨w,a⟩),(e _ u).2] at l
  exact a (l ▸ hj)

theorem induced_mem (act : Action M J H) (s : M.sub L J) (g : M.obj) :
    M.mem g (induced M J H L) ↔
    ∃ h, M.mem h H ∧ Pointwise M (diff M J L) h ∧ IU224.restrict M L h = g := by
  rw [induced,IU224.on_iff _ (p:=fun g =>
    ∃ h, M.mem h H ∧ Pointwise M (diff M J L) h ∧ IU224.restrict M L h = g) (by
      unfold Pointwise IU224.restrict IU224.graph
      repeat' first | with_reducible apply V.pick | fc1),IU224.maps_iff]
  refine ⟨And.right,fun l => ⟨?_,l⟩⟩
  obtain ⟨h,hh,v,rfl⟩ := l
  exact ⟨fun j hj => by rw [rest_read _ hj]; exact fixed_moves act s hh v hj,
    (IU224.rest_maps s (act.maps _ hh)).2⟩

theorem induced_action (act : Action M J H) (s : M.sub L J) :
    Action M L (induced M J H L) := by
  have a := induced_mem act s
  refine ⟨?_,?_,?_,?_⟩
  · intro g hg
    obtain ⟨h,hh,v,rfl⟩ := (a _).mp hg
    exact ⟨fun j hj => by rw [rest_read _ hj]; exact fixed_moves act s hh v hj,
      (IU224.rest_maps s (act.maps _ hh)).2⟩
  · obtain ⟨h,hh,e⟩ := act.id
    exact ⟨_,(a _).mpr ⟨h,hh,fun j hj => e _ ((diff_spec _ _ _ _).mp hj).1,rfl⟩,
      fun j hj => (rest_read _ hj).trans (e _ (s j hj))⟩
  · intro g hg
    obtain ⟨h,hh,v,rfl⟩ := (a _).mp hg
    obtain ⟨k,hk,e⟩ := act.inv _ hh
    have w : Pointwise M (diff M J L) k := by
      intro j hj
      have u := (e j ((diff_spec _ _ _ _).mp hj).1).2
      rwa [v _ hj] at u
    refine ⟨_,(a _).mpr ⟨k,hk,w,rfl⟩,fun j hj => ?_⟩
    rw [rest_read _ hj,rest_read _ hj,rest_read _ (fixed_moves act s hk w hj),
      rest_read _ (fixed_moves act s hh v hj)]
    exact e _ (s _ hj)
  intro g k hg hk
  obtain ⟨x,hx,v,rfl⟩ := (a _).mp hg
  obtain ⟨y,hy,w,rfl⟩ := (a _).mp hk
  obtain ⟨h,hh,e⟩ := act.mul _ _ hx hy
  have z : Pointwise M (diff M J L) h := by
    intro j hj
    rw [e _ ((diff_spec _ _ _ _).mp hj).1,v _ hj,w _ hj]
  refine ⟨_,(a _).mpr ⟨h,hh,z,rfl⟩,fun j hj => ?_⟩
  rw [rest_read _ hj,rest_read _ hj,rest_read _ (fixed_moves act s hx v hj),e _ (s _ hj)]

def Unmarked (M : Model.{u}) (J p : M.obj) :=
  IU224.onSet M J fun j => read M p j = M.empty

theorem unmarked_mem (j : M.obj) : M.mem j (Unmarked M J p) ↔ M.mem j J ∧ read M p j = M.empty :=
  IU224.on_iff J (p:=fun j => read M p j = M.empty) (by fo) j

theorem old_sub (p : M.obj) : M.sub (Unmarked M J p) J := fun _ h => ((unmarked_mem _).mp h).1

theorem fix_marked (act : Action M J H) (pr : ProperPattern M I a J b p)
    (hh : M.mem h H) (al : Aligned M I a J p r y) (al' : Aligned M I a J p r w)
    (e : ∀ j, M.mem j J → read M w (read M h j) = read M y j) :
    Pointwise M (diff M J (Unmarked M J p)) h := by
  intro j hj
  obtain ⟨u,v⟩ := (diff_spec _ _ _ _).mp hj
  have k := (act.maps _ hh).1 _ u
  have eq : read M p (read M h j) = read M p j := by
    rw [← al' _ k,← al j u,mark,mark,e _ u]
  apply byContradiction
  intro ne
  apply v
  apply (unmarked_mem _).mpr
  refine ⟨u,M.ext _ _ fun i => ⟨fun hi => ?_,fun hi => (M.empty_spec _ hi).elim⟩⟩
  exact ((pr j u).2.1 _ k (Ne.symm ne) i hi (eq.symm ▸ hi)).elim

end Joined224
