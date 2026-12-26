import IU881Slice
/-! Extract a single internal h from conditional constants by uniqueness,
then exclude it for each coordinate. No simultaneous representative
selection over arbitrary x is made. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i : Γ → N M}


def coord (M : Model.{u}) (I a f j d : M.obj) (z : Real M) :=
  read M (second M (output M I a f d z)) j

def fixedAt (M : Model.{u}) (I a f j d t : M.obj) :=
  M.mem t (degrees M) ∧ Fair M fun z => coord M I a f j d z = t

def constantAt (M : Model.{u}) (I a f j d : M.obj) :=
  pick (degree (zeroTape M)) (fixedAt M I a f j d)

theorem fixedD (I a p j : M.obj) (u : V A f) (v : V A g) :
    D A fun x => fixedAt M I a p j (f x) (g x) := by
  apply D.and (v.mem (V.const _))
  apply fairD
  intro Δ B l t e k
  have out := (V.const p).rd ((u.pull e).ord (vectorV I a k))
  exact ((secondV out).rd (V.const _)).eq (v.pull e)

theorem constantV (I a p j : M.obj) (u : V A f) :
    V A fun x => constantAt M I a p j (f x) :=
  V.pick (V.const _) (fixedD _ _ _ _ u.up (V.last _))

theorem constant_in (I a f j d : M.obj) :
    M.mem (constantAt M I a f j d) (degrees M) := by
  unfold constantAt
  rcases (pick_iff (degree (zeroTape M)) (fixedAt M I a f j d) _).mp rfl with
    ⟨u,_⟩|⟨e,_⟩
  · exact u.1
  · rw [e]; exact in_degrees _

theorem constant_spec (proper : ¬ Fair M (fun _ => False)) {I a f j d t : M.obj}
    (h : fixedAt M I a f j d t) : constantAt M I a f j d = t := by
  apply pick_spec h
  intro s hs
  exact Classical.byContradiction fun ne => proper
    ((h.2.inter hs.2).mono fun _ v => ne (v.2.symm.trans v.1))

theorem coord_in {I J f j d : M.obj} (hf : Maps M (source M I) (source M J) f)
    (hj : M.mem j J) (hd : M.mem d (degrees M)) (a : M.obj) (z : Real M) :
    M.mem (coord M I a f j d z) (degrees M) := by
  obtain ⟨x,y,_,hy,e⟩ := (mem_cross _ _ _).mp (hf.2 _ (in_cross hd (vector_in I a z)))
  unfold coord output
  rw [e,snd_pair]
  exact ((mem_vectors _ _).mp hy).2 _ hj

/-- For each j, on a single cone of leading inputs, *no* degree value
is a conditional constant. The existential cone base precedes the value. -/
theorem no_conditional_constant (ad : AD M) (proper : ¬ Fair M (fun _ => False))
    {I J a b f : M.obj} (hf : Maps M (source M I) (source M J) f)
    (law : ∀ B, M.sub B (source M J) →
      (M.mem B (outer M J b) ↔ M.mem (pull M (source M I) f B) (outer M I a)))
    {j} (hj : M.mem j J) :
    cones M fun d => ∀ t, ¬ Fair M (fun z => coord M I a f j d z = t) := by
  have d := constantV I a f j (V.root M)
  have h := maps_graph d (X:=degrees M) (Y:=degrees M)
    (fun _ _ => constant_in _ _ _ _ _)
  obtain ⟨c,hc⟩ := exclude_leader_only ad hf law j hj _ h
  refine ⟨c,fun x hx t ht => ?_⟩
  have u : M.mem t (degrees M) := by
    apply Classical.byContradiction
    intro k
    exact proper (ht.mono fun z e => k (e ▸ coord_in hf hj (in_degrees x) a z))
  have eq := constant_spec proper (show fixedAt M I a f j (degree x) t from ⟨u,ht⟩)
  apply proper; apply ((hc x hx).inter ht).mono
  intro z p
  apply p.1
  rw [rd_graph d (in_degrees x),eq]
  exact p.2

theorem inner_if_bad_coin {I a J b : M.obj} (bad : Fair M (fun _ => False)) :
    RK M (vectors M J) (coins M J b) (vectors M I) (coins M I a) := by
  have h := maps_graph (V.const (A:=base M) (vector M J b (zeroTape M)))
    (X:=vectors M I) (fun _ _ => vector_in _ _ _)
  refine ⟨_,h,fun B hB => ?_⟩
  rw [mem_coins,mem_coins,and_iff_right hB,and_iff_right (pull_sub _ _ _)]
  exact iff_of_true (bad.mono (fun _ h => h.elim)) (bad.mono (fun _ h => h.elim))

theorem empty_target (I a b : M.obj) :
    RK M (vectors M M.empty) (coins M M.empty b) (vectors M I) (coins M I a) := by
  have h := maps_graph (V.const (A:=base M) (vector M M.empty b (zeroTape M)))
    (X:=vectors M I) (fun _ _ => vector_in _ _ _)
  refine ⟨_,h,fun B hB => ?_⟩
  rw [mem_coins,mem_coins,and_iff_right hB,and_iff_right (pull_sub _ _ _)]
  apply fair_congr; intro z
  rw [mem_pull,and_iff_right (vector_in _ _ _),rd_graph (V.const _) (vector_in _ _ _),
      empty_vector,empty_vector]

theorem empty_source (ad : AD M) {J a b : M.obj}
    (red : RK M (source M J) (outer M J b) (source M M.empty) (outer M M.empty a)) :
    RK M (vectors M J) (coins M J b) (vectors M M.empty) (coins M M.empty a) := by
  by_cases bad : Fair M (fun _ => False)
  · exact inner_if_bad_coin bad
  suffices J = M.empty by subst J; exact empty_target _ _ _
  apply M.ext; intro j
  refine ⟨fun hj => ?_,fun h => (M.empty_spec _ h).elim⟩
  obtain ⟨f,hf,e⟩ := red
  obtain ⟨x,hx⟩ := no_conditional_constant ad bad hf e hj
  exfalso
  apply hx x (TLe.refl _) (read M (second M (read M f (M.ordered (degree x) M.empty))) j)
  apply (fair_true M).mono; intro z _
  unfold coord output; rw [empty_vector]
end IU881
