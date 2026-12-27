import RN223Copies
open IU16410 IU823FO.Machine IU222FO
open IU823FO hiding row
noncomputable section
namespace IU223FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U : M.obj}
variable {p : M.obj}

def Disjoint (M : Model.{u}) (F G : M.obj) :=
  ∀ i, M.mem i F → ¬ M.mem i G

def pairOut (M : Model.{u}) (I a Y W r : M.obj) :=
  M.ordered (Output M I a Y r) (Output M I a W r)

def pairCopy (M : Model.{u}) (I a Y W p t : M.obj) :=
  M.ordered (Output M I a Y (copy M I p 0 t)) (Output M I a W (copy M I p 1 t))

def PairLaw (M : Model.{u}) (I a Y W : M.obj) :=
  ∀ p, Emb M I p → ∀ b,
    Typical M I (fun r => M.mem (pairOut M I a Y W r) b) ↔
    Typical M M.omega (fun t => M.mem (pairCopy M I a Y W p t) b)

theorem cohere (s : Reads M I F a Y) {f g : M.obj → M.obj}
    (h : Into M I J f) (k : Into M I J g)
    (same : ∀ i, M.mem i F → f i = g i) :
    Typical M J (fun t => Output M I a Y (sel M I t f) = Output M I a Y (sel M I t g)) := by
  obtain ⟨u,B,r⟩ := s
  apply (typical_pair (pull h r) (pull k r)).imp
  intro t _ z
  have e : draw M F a (sel M I t f) = draw M F a (sel M I t g) := by
    apply draw_congr
    intro i hi
    rw [sel_at h.1 _ (u.1 _ hi),sel_at k.1 _ (u.1 _ hi),same _ hi]
  apply (z.2.2 _).mp
  unfold Output
  rw [← e]
  exact (z.1.2 _).mpr rfl

theorem eq_rates {P Q : M.obj → Prop} (h : Typical M I (fun r => P r ↔ Q r)) :
    Typical M I P ↔ Typical M I Q :=
  ⟨fun u => (typical_pair h u).imp fun _ _ v => v.1.mp v.2,
   fun u => (typical_pair h u).imp fun _ _ v => v.1.mpr v.2⟩

theorem disjoint_pair (sec : Sections M) (s : Reads M I F a Y)
    (w : Reads M I G a W) (d : Disjoint M F G) : PairLaw M I a Y W := by
  intro p hp b
  let f := fun i => addr M p (if M.mem i G then 1 else 0) i
  have hf : V (base M) f := by unfold f addr slot; apply Num.v; fu
  have u : Into M I M.omega f :=
    ⟨hf,fun _ _ => N.ok _,fun _ _ hi hj e => slot_inj hp hi hj (cp_inj (N.ext e)).2⟩
  have l := cohere s u (into_copy hp 0)
    (fun i hi => by unfold f; rw [ite_eq_right (d i hi)])
  have r := cohere w u (into_copy hp 1) (fun i hi => by unfold f; rw [ite_eq_left hi])
  have code : D (base M) (fun t => M.mem (pairOut M I a Y W (sel M I t f)) b) := by
    unfold pairOut Output f addr slot
    repeat' first | with_reducible apply d_sel | cp223step
  apply Iff.trans (pull_iff sec (countable_omega M) u
    (P:=fun t => M.mem (pairOut M I a Y W t) b) code).symm
  apply eq_rates
  apply (typical_pair l r).imp
  intro t _ z
  unfold pairOut pairCopy copy
  rw [z.1,z.2]

def Avoid (M : Model.{u}) (I a W x y : M.obj) :=
  ∀ z : Real M, Cone M z x → Cone M z y → Known M I a W z

theorem avoid_copy (ad : AD M) (sec : Sections M) (hp : Emb M I p)
    (y : OneOutput M I Y) (W a : M.obj) :
    Typical M M.omega (fun t => Avoid M I a W (Output M I a Y (copy M I p 0 t))
      (Output M I a W (copy M I p 1 t))) := by
  obtain ⟨K,k⟩ := replace I (vaddr M p 0)
  have sub : M.sub K M.omega := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := (k _).mp hi
    exact N.ok _
  have ex (i) (h : M.mem i I) : M.mem (addr M p 0 i) K := (k _).mpr ⟨i,h,rfl⟩
  have dis (i) : ¬ M.mem (addr M p 1 i) K := by
    intro h
    obtain ⟨j,_,e⟩ := (k _).mp h
    exact nz (cp_inj (N.ext e)).1
  have u : Into M I (diff M M.omega K) (addr M p 1) :=
    ⟨vaddr _ _ _,fun i _ => (diff_spec _ _ _ _).mpr ⟨N.ok _,dis i⟩,(into_copy hp 1).2.2⟩
  apply (section_iff sec (countable_omega M) sub (diff_spec _ _ _)
    (P:=fun t => Avoid M I a W (Output M I a Y (copy M I p 0 t))
      (Output M I a W (copy M I p 1 t))) (by unfold Avoid Known Positive Output; cp223)).mpr
  apply typical_all
  intro r _
  have l (t) : copy M I p 0 (splice M M.omega K r t) = copy M I p 0 r :=
    sel_congr (vaddr _ _ _) (fun i hi => by rw [splice_at (sub _ (ex i hi)),ite_eq_left (ex i hi)])
  have q (t) : copy M I p 1 (splice M M.omega K r t) = copy M I p 1 t :=
    sel_congr (vaddr _ _ _) (fun i hi => by rw [splice_at ((into_copy hp 1).2.1 _ hi),ite_eq_right (dis i)])
  have a₀ : Typical M I (fun t => Avoid M I a W (Output M I a Y (copy M I p 0 r))
      (Output M I a W t)) := by
    apply cone_all ad ⟨p,hp⟩ (y _ (draw_degrees M I a (copy M I p 0 r)))
      (fun z t => Cone M z (Output M I a W t) → Known M I a W z)
    · intro g
      unfold Known Positive Output
      cp223
    intro z _
    by_cases b : Known M I a W z
    · exact typical_all (fun _ _ _ => b)
    have v : Null M I (fun t => Cone M z (Output M I a W t)) := byContradiction b
    exact v.subset fun _ _ e => byContradiction fun n => e (fun h => (n h).elim)
  apply (pull u a₀).imp
  intro t _ h
  rw [l,q]
  exact h

theorem pair_space {x y : M.obj} (hx : ∃ z : Real M, degree z = x)
    (hy : ∃ z : Real M, degree z = y) :
    M.mem (M.ordered x y) (M.power (M.power (degreeSpace M))) := by
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨w,rfl⟩ := hy
  apply (M.power_spec _ _).mpr
  intro v hv
  apply (M.power_spec _ _).mpr
  intro r hr
  rcases (M.pair_spec _ _ _).mp hv with rfl|rfl
  · rcases (M.pair_spec _ _ _).mp hr with rfl|rfl <;> exact degree_bound _
  · rcases (M.pair_spec _ _ _).mp hr with rfl|rfl <;> exact degree_bound _

theorem pair_iff (ad : AD M) (sec : Sections M) (c : CountableIn M I)
    (y : OneOutput M I Y) (v : OneOutput M I W)
    (s : Reads M I F a Y) (w : Reads M I G a W) :
    PairLaw M I a Y W ↔ Disjoint M F G := by
  refine ⟨?_,disjoint_pair sec s w⟩
  intro h i hi hg
  obtain ⟨p,hp⟩ := c
  obtain ⟨b,e⟩ := sep (M.power (M.power (degreeSpace M))) (p:=fun z =>
    ∃ x y, z = M.ordered x y ∧ Avoid M I a W x y)
    (by unfold Avoid Known Positive Output; cp223)
  have t : Typical M I (fun r => M.mem (pairOut M I a Y W r) b) := by
    apply (h p hp b).mpr
    apply (avoid_copy ad sec hp y W a).imp
    intro r _ k
    exact (e _).mpr ⟨pair_space (y _ (draw_degrees _ _ _ _)) (v _ (draw_degrees _ _ _ _)),_,_,rfl,k⟩
  have q := avoids sec (I:=I) ⟨p,hp⟩ v (s.1.1 _ hi) a
  obtain ⟨r,_,b',n,l,m⟩ := witness (I:=I) ⟨p,hp⟩
    (typical_pair t (typical_pair q (typical_pair (read_exact s) (read_exact w))))
  obtain ⟨x,z,eq,a₀⟩ := ((e _).mp b').2
  obtain ⟨rfl,rfl⟩ := op_inj (M:=M) eq
  exact n (a₀ _ ((l _).mp hi).2 ((m _).mp hg).2)

end IU223FO
