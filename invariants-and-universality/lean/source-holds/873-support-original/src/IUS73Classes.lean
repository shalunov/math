import IUS73Halves
/-! Internal enumeration of each actual output class and avoidance
of every fixed lower cone. The codes are the physical oracle indices. -/
open IU16410 IU823FO IU881 IU821FO IU873 Classical
noncomputable section
namespace IU873Support
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x y z : Γ → Real M}
variable {I a H : M.obj} {b : Real M}

open IU873.Machine (padded paddedD padded_complete padded_inside)

def eval (z : Real M) (p : N M) := tape (padded z p)

theorem evalV (u : RV A z) (v : Num A i) : RV A fun a => eval (z a) (i a) :=
  FnV.tape (t:=fun a => padded (z a) (i a))
    (paddedD u.up v.up (Num.norm (V.last _)))

theorem eval_covers {y z : Real M} (e : TLe y z) : ∃ i, eval z i = y := by
  obtain ⟨p,h⟩ := padded_complete e
  refine ⟨p,Real.by_bit fun i => ?_⟩
  rw [eval,(padded_inside z p).bit_tape,h,bit_bool]

def listingValue (z : Real M) (p : M.obj) :=
  let w := eval z (asN M p)
  if degree w = degree z then w.v else z.v

theorem listingD (z : Real M) : V (base M) (listingValue z) := by
  let u := evalV (RV.const z) (Num.norm (V.root M))
  exact V.ite ((V.degree u).eq (V.const _)) u.v (V.const _)

def countableClass (B : M.obj) :=
  ∃ f, Maps M M.omega B f ∧ ∀ y, M.mem y B → ∃ i : N M, read M f i.v = y

theorem countable_fibre (z : Real M) : countableClass (M:=M) (degree z) := by
  refine ⟨graphOn M M.omega (listingValue z),maps_graph (listingD z) ?_,?_⟩
  · intro j _
    unfold listingValue
    dsimp only
    split
    next h =>
      rw [← h]
      exact (degree_spec _ _).mpr ⟨_,rfl,TLe.refl _,TLe.refl _⟩
    exact (degree_spec _ _).mpr ⟨_,rfl,TLe.refl _,TLe.refl _⟩
  intro y t
  obtain ⟨x,rfl,l,r⟩ := (degree_spec _ _).mp t
  obtain ⟨i,e⟩ := eval_covers r
  refine ⟨i,?_⟩
  rw [rd_graph (listingD _) i.ok]
  simp only [listingValue,asN_v,e,ite_eq_left ((degree_eq _ _).mpr ⟨r,l⟩)]

theorem avoids_cone (ad : AD M) {K : M.obj} {c : Real M} (h : Atomless K c)
    (w : Real M) : Fair M (fun t => ∀ y, degree y = draw K c t → ¬TLe y w) := by
  let F := fun i t => degree (eval w i) = draw K c t
  have d : ChoiceDef M F := fun i t => (V.degree (evalV (RV.const w) i)).eq
    (drawV (V.const K) (RV.const c) t)
  apply (fair_iff _).mpr
  intro k
  apply (thin_sum (k:=k) ad d ?_).sub
  · intro t v
    obtain ⟨y,q⟩ := not_forall.mp v
    obtain ⟨e,p⟩ := not_imp.mp q
    obtain ⟨i,rfl⟩ := eval_covers (not_not.mp p)
    exact ⟨i,e⟩
  intro i
  exact ((fair_iff _).mp (h (degree (eval w i))) _).sub fun _ t v => v t.symm

theorem draw_graph (ad : AD M) {K : M.obj} (m : Maps M (degrees M) (degrees M) K)
    (c : Real M) : ∃ G : M.obj, ∃ C : Real M, Borel G C ∧
      Fair M fun t => ∀ y, Rel G t y → degree y = draw K c t := by
  let Q := fun p => ∃ t y : Real M, p = M.ordered t.v y.v ∧ degree y = draw K c t
  have d : D (base M) Q := by
    apply D.exR; apply D.exR
    let t := (RV.view (V.last (base M))).up
    let y := RV.view (V.last (base M).up)
    exact ((V.root M).up.up.eq (t.v.ord y.v)).and
      ((V.degree y).eq (drawV (V.const _) (RV.const _) t))
  obtain ⟨R,l⟩ := sep (M.power (M.power (M.power M.omega))) d
  have typed : Typed M R := by
    intro p r
    obtain ⟨x,y,e,_⟩ := ((l _).mp r).2
    exact ⟨x,y,e⟩
  have tot : Total M R := by
    intro t
    obtain ⟨y,e⟩ := (mem_degrees _).mp (m.2 _ (in_degrees (join c t)))
    exact ⟨y,(l _).mpr ⟨pair_bound ((M.power_spec _ _).mpr t.sub)
      ((M.power_spec _ _).mpr y.sub),t,y,rfl,e.symm⟩⟩
  obtain ⟨G,C,E,g,s,u⟩ := printed_local_selection_measure_821 M ad R typed tot
  refine ⟨G,C,g,small_fair s (fun t r y v => ?_)⟩
  obtain ⟨x,z,e,w⟩ := ((l _).mp (u _ _ r v)).2
  obtain ⟨e₁,e₂⟩ := op_inj (M:=M) e
  rwa [Real.ext e₁,Real.ext e₂]
end IU873Support
