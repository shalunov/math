import IU225Omission
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Necessity
open IU225.Avoid IU225.Shuffle IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {A B : ListCode M} {a b c d E F H Z : M.obj} {q x y z i j : N M}

open IU225.AEToFull
namespace Chart
open IU222FO
variable {I J j r t : M.obj}

theorem lossFlip (u : FlipPair M I r t) (a H j : M.obj)
    (b : Loss M I a H j r) : Loss M I a H j t := by
  obtain ⟨x,hx,s,l⟩ := b
  have e := flip_draw u a
  have p : draw M (erase M I j) a r = draw M (erase M I j) a t :=
    draw_congr fun i hi => tail_degree (u i ((erase_spec _ _ _ _).mp hi).1)
  refine ⟨x,by unfold Output at *; rwa [← e],?_,by unfold Lives; rwa [← p]⟩
  rw [← s]
  apply M.ext
  intro i
  rw [support_spec _ _ _ _ _ _,support_spec _ _ _ _ _ _]
  apply and_congr_right
  intro hi
  have k : degree (X M a r i) = degree (X M a t i) :=
    (array_read (drawn M I a r) hi).symm.trans (by rw [e,array_read (drawn M I a t) hi])
  exact ⟨fun ⟨y,hy,w⟩ => ⟨y,hy,(sameDegree k).trans w⟩,
    fun ⟨y,hy,w⟩ => ⟨y,hy,(sameDegree k.symm).trans w⟩⟩

theorem lossTypical (ad : AD M) (c : CountableIn M I) (b : Positive M I (Loss M I a H j)) :
    Typical M I (Loss M I a H j) :=
  ((fair_facts_of_ad M ad).zero_one c _ (lossD _ _ _ (V.const _) (V.root M))
    (fun r t _ _ h => ⟨lossFlip h _ _ _,lossFlip (fun i hi => by
      obtain ⟨n,w⟩ := h i hi
      exact ⟨n,fun k hk => (w k hk).symm⟩) _ _ _⟩)).resolve_right b

/-- A degree in the actual one-row output fails to compute even the row
and disappears on almost every independent redraw of just that row. -/
def Escapes (M : Model.{u}) (Q : M.obj) (u : Real M) (j t : M.obj) :=
  ∃ x : Real M, M.mem (degree x) (read M Q (degree (join u (IU222FO.row M t j)))) ∧
    ¬ TLe (join u (IU222FO.row M t j)) x ∧
    Null M (single M j) (fun z =>
      M.mem (degree x) (read M Q (degree (join u (IU222FO.row M z j)))))

def Frozen (M : Model.{u}) (I a H j r : M.obj) :=
  ∃ Q, unary M Q ∧
    (∀ x : Real M, read M Q (degree x) = read M H (pasteDegree M I a r j (degree x))) ∧
    Typical M (single M j) (Escapes M Q (IU222FO.row M a j) j)

/-- A positive event of losses produces bad unary maps for almost every
freezing of all other coordinates. Every map is an actual graph section. -/
theorem frozen_loss (ad : AD M) (c : CountableIn M I)
    (h : IU222FO.FiniteOutput M I H) (hj : M.mem j I)
    (b : Positive M I (Loss M I a H j)) :
    Typical M (erase M I j) (Frozen M I a H j) := by
  let J := erase M I j
  have part : Complement M I (single M j) J := diff_spec _ _ _
  have m := fair_facts_of_ad M ad
  have good := (section_iff m.sections c (retained part) (omitted hj part)
    (P:=Loss M I a H j) (lossD _ _ _ (V.const _) (V.root M))).mp (lossTypical ad c b)
  apply good.imp
  intro r _ v
  obtain ⟨Q,q,e⟩ := slice_graph h a r j
  let u := IU222FO.row M a j
  have eq (t) : Output M I a H (splice M I J r t) =
      read M Q (degree (join u (IU222FO.row M t j))) := by
    rw [Output,redraw_splice part,draw_redraw,e]
  refine ⟨Q,q,e,v.imp ?_⟩
  rintro t _ ⟨x,hx,s,l⟩
  rw [eq] at hx
  refine ⟨x,hx,?_,?_⟩
  · intro k
    have g := support_spec M I a (splice M I J r t) (degree x) j
    rw [s] at g
    apply M.empty_spec j
    refine g.mpr ⟨hj,x,rfl,?_⟩
    rw [X,redraw_splice part,redraw_at hj,ite_eq_left rfl]
    exact k
  let P := fun z => M.mem (degree x) (read M Q (degree (join u (IU222FO.row M z j))))
  have z := m.zero_one (finite_countable (single_fin M j)) P
    (by unfold P IU222FO.row; fb222) (fun y z _ _ flip => by
      obtain ⟨p1,p2⟩ := (degree_eq _ _).mp (tail_degree (flip j (single_mem.mpr rfl)))
      have eq' := (degree_eq (join u (IU222FO.row M y j)) (join u (IU222FO.row M z j))).mpr
        ⟨join_le (join_l _ _) (p1.trans (join_r _ _)),join_le (join_l _ _) (p2.trans (join_r _ _))⟩
      unfold P; rw [eq'])
  apply z.resolve_left
  intro y
  apply l
  have de : diff M I J = single M j :=
    M.ext _ _ fun i => (diff_spec M I J i).trans ((omitted hj part i).symm)
  change Conditional M I J (diff M I J) a H (draw M J a (splice M I J r t)) (degree x)
  rw [de,keep_draw (retained part),conditional_iff]
  exact y.imp fun t _ ht => by rw [eq]; exact ht

theorem refutes_slice {u : Real M} {Q : M.obj} (ad : AD M)
    (h : Typical M (single M j) (Escapes M Q u j)) :
    ¬ ∃ K, FiniteIn M K ∧ DegreeSet M K ∧ Typical M (single M j) (fun t =>
      let y := join u (IU222FO.row M t j)
      let B := read M Q (degree y)
      M.sub K B ∧ ∀ d, M.mem d B → ¬ M.mem d K → Cone M y d) := by
  rintro ⟨K,_,_,g⟩
  have m := fair_facts_of_ad M ad
  have c := finite_countable (single_fin M j)
  obtain ⟨r,_,⟨x,hx,nx,t⟩,p⟩ := IU222FO.realize m c (typical_pair h g)
  have k : M.mem (degree x) K := by
    apply byContradiction
    intro no
    obtain ⟨w,e,le⟩ := p.2 _ hx no
    exact nx (le.trans (sameDegree e))
  have pos := g.imp (P:=fun z => M.mem (degree x)
    (read M Q (degree (join u (IU222FO.row M z j))))) (fun _ _ w => w.1 _ k)
  have n : Typical M (single M j) (fun z => ¬ M.mem (degree x)
      (read M Q (degree (join u (IU222FO.row M z j))))) :=
    t.subset (fun _ _ b => byContradiction b)
  obtain ⟨_,_,p1,p2⟩ := IU222FO.realize m c (typical_pair pos n)
  exact p2 p1
end Chart

end IU225.Necessity
