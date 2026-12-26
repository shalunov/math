import IU881Law
open IU16410 IU823FO Classical
noncomputable section
namespace IU881
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i : Γ → N M}


def first (M : Model.{u}) (t : M.obj) :=
  pick M.empty fun x => ∃ y, t = M.ordered x y
def second (M : Model.{u}) (t : M.obj) :=
  pick M.empty fun y => ∃ x, t = M.ordered x y

theorem firstV (hf : V A f) : V A (fun x => first M (f x)) := by
  unfold first; apply V.pick (V.const _); fo
theorem secondV (hf : V A f) : V A (fun x => second M (f x)) := by
  unfold second; apply V.pick (V.const _); fo

@[simp] theorem fst_pair (x y : M.obj) : first M (M.ordered x y) = x :=
  pick_spec ⟨y,rfl⟩ (fun _ ⟨_,e⟩ => (op_inj (M:=M) e).1.symm)
@[simp] theorem snd_pair (x y : M.obj) : second M (M.ordered x y) = y :=
  pick_spec ⟨x,rfl⟩ (fun _ ⟨_,e⟩ => (op_inj (M:=M) e).2.symm)

theorem Fair.mono {p q : Real M → Prop} (h : Fair M p)
    (e : ∀ z, p z → q z) : Fair M q :=
  fun k => let ⟨O,b,c⟩ := h k
           ⟨O,b,fun z hn => c z (fun u => hn (e z u))⟩

theorem fair_congr {p q : Real M → Prop} (e : ∀ z, p z ↔ q z) :
    Fair M p ↔ Fair M q := by rw [show p = q from funext fun x => propext (e x)]

theorem cone_congr {p q : M.obj → Prop}
    (e : ∀ d, M.mem d (degrees M) → (p d ↔ q d)) : cones M p ↔ cones M q := by
  unfold cones
  exact exists_congr fun _ => forall_congr' fun x =>
    imp_congr_right fun _ => e (degree x) (in_degrees _)

theorem cone_const {p : Prop} : cones M (fun _ => p) ↔ p :=
  ⟨fun ⟨b,h⟩ => h b (TLe.refl _), fun h => ⟨view M M.empty, fun _ _ => h⟩⟩

def fiber (M : Model.{u}) (X B d : M.obj) :=
  cut M X (fun z => M.mem (M.ordered d z) B)

theorem fiberV (X B : M.obj) (u : V A f) :
    V A (fun x => fiber M X B (f x)) := by
  unfold fiber; sets881

theorem mem_fiber (X B d z : M.obj) :
    M.mem z (fiber M X B d) ↔ M.mem z X ∧ M.mem (M.ordered d z) B := by
  unfold fiber; rw [mem_cut _ (by fo)]

theorem fiber_sub (X B d : M.obj) : M.sub (fiber M X B d) X :=
  fun _ h => ((mem_fiber _ _ _ _).mp h).1

def fullRows (M : Model.{u}) (I a B : M.obj) :=
  cut M (degrees M) (fun d => M.mem (fiber M (vectors M I) B d) (coins M I a))

theorem mem_fullRows (I a B d : M.obj) :
    M.mem d (fullRows M I a B) ↔ M.mem d (degrees M) ∧
      M.mem (fiber M (vectors M I) B d) (coins M I a) := by
  unfold fullRows; rw [mem_cut _ ((fiberV _ _ (V.root M)).mem (V.const _))]

theorem coins_fiber (I a B d : M.obj) :
    M.mem (fiber M (vectors M I) B d) (coins M I a) ↔
      Fair M fun z => M.mem (M.ordered d (vector M I a z)) B := by
  rw [mem_coins,and_iff_right (fiber_sub _ _ _)]
  apply fair_congr; intro z; rw [mem_fiber,and_iff_right (vector_in _ _ _)]

/-- At every event the directly formed law agrees with the internal
Martin measure of the set of full P(a)-sections, in this order. -/
theorem tensor (I a B : M.obj) (hB : M.sub B (cross M (degrees M) (vectors M I))) :
    M.mem B (outer M I a) ↔ M.mem (fullRows M I a B) (martin M) := by
  have h : M.sub (fullRows M I a B) (degrees M) :=
    fun _ hd => ((mem_fullRows _ _ _ _).mp hd).1
  rw [mem_outer,and_iff_right hB,mem_martin,and_iff_right h]
  apply cone_congr; intro d hd
  rw [mem_fullRows,and_iff_right hd,coins_fiber]

def keepFirst (M : Model.{u}) (I f : M.obj) :=
  graphOn M (cross M (degrees M) (vectors M I))
    (fun t => M.ordered (first M t) (read M f (second M t)))

theorem keep_maps {I J f : M.obj} (h : Maps M (vectors M I) (vectors M J) f) :
    Maps M (cross M (degrees M) (vectors M I)) (cross M (degrees M) (vectors M J))
      (keepFirst M I f) := by
  apply maps_graph ((firstV (V.root M)).ord ((V.const _).rd (secondV (V.root M))))
  intro t ht
  obtain ⟨x,y,hx,hy,rfl⟩ := (mem_cross _ _ _).mp ht
  rw [fst_pair,snd_pair]; exact in_cross hx (h.2 y hy)

theorem keep_read {d I z : M.obj} (f : M.obj) (hd : M.mem d (degrees M))
    (hz : M.mem z (vectors M I)) :
    read M (keepFirst M I f) (M.ordered d z) = M.ordered d (read M f z) := by
  unfold keepFirst
  rw [rd_graph ((firstV (V.root M)).ord ((V.const _).rd (secondV (V.root M))))
    (in_cross hd hz),fst_pair,snd_pair]

/-- The easy direction constructs a single internal graph. It neither
selects representatives nor assumes that reducing maps are Borel. -/
theorem retain_outer {I a J b : M.obj}
    (h : RK M (vectors M J) (coins M J b) (vectors M I) (coins M I a)) :
    RK M (cross M (degrees M) (vectors M J)) (outer M J b)
      (cross M (degrees M) (vectors M I)) (outer M I a) := by
  obtain ⟨f,hf,e⟩ := h
  refine ⟨keepFirst M I f,keep_maps hf,fun B hB => ?_⟩
  rw [tensor _ _ _ hB,tensor _ _ _ (pull_sub _ _ _)]
  apply iff_of_eq; apply congrArg (fun S => M.mem S (martin M))
  apply M.ext; intro d
  rw [mem_fullRows,mem_fullRows]
  apply and_congr_right; intro hd
  rw [e _ (fiber_sub _ _ _)]
  apply iff_of_eq; apply congrArg (fun S => M.mem S (coins M I a))
  apply M.ext; intro z
  rw [mem_pull,mem_fiber,mem_fiber]
  apply and_congr_right; intro hz
  rw [mem_pull,keep_read _ hd hz,and_iff_right (in_cross hd hz),
      and_iff_right (hf.2 _ hz)]

/-- On the empty list the sole vector is the internal empty graph. -/
theorem empty_vector (a : M.obj) (z : Real M) : vector M M.empty a z = M.empty := by
  apply M.ext; intro t
  rw [(vector_maps _ _ _).1]
  exact ⟨fun ⟨_,hx,_⟩ => (M.empty_spec _ hx).elim,fun h => (M.empty_spec _ h).elim⟩
end IU881
