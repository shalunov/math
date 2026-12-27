import IU8101PExceptional
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R E μ ν W O Z L B F P I : M.obj} {h : N M}

theorem descend (e : Event (piChart M X Dm I) Z) (i : BlockInvariant M X E I Z) :
    ∃ U, M.sub U (Q M X E I) ∧ pullQ M X E I U = Z := by
  have d : D (base M) (fun u => ∃ z, M.mem z Z ∧ q M X E I z = u) := by
    apply D.ex
    exact ((V.last _).mem (V.const _)).and ((q_internal _ _ _ (V.last _)).eq (V.root M).up)
  obtain ⟨U,u⟩ := sep (Q M X E I) d
  refine ⟨U,fun _ b => ((u _).mp b).1,?_⟩
  apply M.ext
  intro x
  rw [pullQ_spec,u]
  exact ⟨fun ⟨b,_,z,h,l⟩ => (i z x (e.1 _ h) b l).mp h,
    fun y => ⟨e.1 _ y,q_mem (e.1 _ y),x,y,rfl⟩⟩

def Roster (M : Model.{u}) (X Dm E ν G : M.obj) :=
  On M M.omega G ∧ ∀ i : N M, SmallCylinder M X Dm E ν (read M G i.v)

def Covers (M : Model.{u}) (X Dm E ν Z : M.obj) :=
  ∃ G, Roster M X Dm E ν G ∧ ∀ x, M.mem x Z → ∃ i : N M, M.mem x (read M G i.v)

def avoid (M : Model.{u}) (G x : M.obj) := ∀ i : N M, ¬ M.mem x (read M G i.v)

theorem interleave (u : SmallCylinder M X Dm E ν B)
    (l : ∀ i : N M, SmallCylinder M X Dm E ν (barrier M X Dm E ν L O h i))
    (r : ∀ i : N M, SmallCylinder M X Dm E ν (barrier M X Dm E ν F P h i)) :
    ∃ G, Roster M X Dm E ν G ∧ ∀ x, avoid M G x →
      ¬ M.mem x B ∧ (∀ i, ¬ M.mem x (barrier M X Dm E ν L O h i)) ∧
        (∀ i, ¬ M.mem x (barrier M X Dm E ν F P h i)) := by
  let Y := fun k : N M => if lo k = 0 then barrier M X Dm E ν L O h (hi k)
    else if lo k = S 0 then barrier M X Dm E ν F P h (hi k) else B
  have v : V (base M) (fun z => Y (asN M z)) := by
    have i := Num.norm (V.root M)
    apply V.ite (i.lo.eq (Num.const _)) (barrierV _ _ _ _ _ _ _ i.hi)
    exact V.ite (i.lo.eq (Num.const _)) (barrierV _ _ _ _ _ _ _ i.hi) (V.const _)
  let G := tab M M.omega fun z => Y (asN M z)
  have y (i : N M) : read M G i.v = Y i := by unfold G;rw [(tab_spec _ v).2 _ i.ok,asN_v]
  refine ⟨G,⟨(tab_spec M.omega v).1,?_⟩,?_⟩
  · intro i
    rw [y]
    unfold Y
    split
    · exact l _
    split
    · exact r _
    exact u
  intro x d
  have nz (n : N M) : S n ≠ 0 := fun e => lt0 n (e ▸ next n)
  have ne : S (S (0 : N M)) ≠ S 0 := fun e => ir (S 0) (e ▸ next (S 0))
  refine ⟨?_,fun i => ?_,fun i => ?_⟩
  · have t := d (cp (S (S 0)) 0)
    rw [y] at t
    unfold Y at t
    rwa [lo_cp,ite_eq_right (nz _),ite_eq_right ne] at t
  · have t := d (cp 0 i)
    rw [y] at t
    unfold Y at t
    rwa [lo_cp,hi_cp,ite_eq_left rfl] at t
  have t := d (cp (S 0) i)
  rw [y] at t
  unfold Y at t
  rwa [lo_cp,hi_cp,ite_eq_right (nz _),ite_eq_left rfl] at t

def HeadRepresentation (M : Model.{u}) (X Dm E ν Z : M.obj) (h : N M) :=
  let I := initial M h.v
  ∃ U G, M.sub U (Q M X E I) ∧ Event (piChart M X Dm I) (pullQ M X E I U) ∧
    Roster M X Dm E ν G ∧ ∀ x, M.mem x (Part M X M.omega) → avoid M G x →
      (M.mem x Z ↔ M.mem (rest M I (q M X E M.omega x)) U)

theorem recover (ad : AD M) (c : CBER M X Dm C R E)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν)
    (erg : EventuallyErgodic M X Dm E μ h) (z : BlockInvariant M X E M.omega Z)
    (v : Witnesses M X Dm ν Z L O) (w : Witnesses M X Dm ν (ClopenDiff M (Part M X M.omega) Z) F P) :
    HeadRepresentation M X Dm E ν Z h := by
  obtain ⟨e,i,n⟩ := missing_small ad c s m v w h
  obtain ⟨A',b,d⟩ := descend e i
  have a := prefix_sub h
  have y : SmallCylinder M X Dm E ν (cylinder M X (initial M h.v) (missing M X E ν L F h)) :=
    ⟨⟨h,A',b,by rwa [d],by rw [d]⟩,cylinder_event a e,n⟩
  obtain ⟨G,g,j⟩ := interleave y (fun i => (barrier_small ad c s m erg v i).1)
    (fun i => (barrier_small ad c s m erg w i).1)
  obtain ⟨u,l⟩ := hit_event ad c s m v h
  obtain ⟨U,r,q'⟩ := descend u l
  refine ⟨U,G,r,by rwa [q'],g,fun x hx av => ?_⟩
  obtain ⟨k,l',r'⟩ := j x av
  have t : M.mem (rest M (initial M h.v) x) (hit M X E ν L h) ↔
      M.mem (rest M (initial M h.v) (q M X E M.omega x)) U := by
    rw [←q',pullQ_spec,and_iff_right (rest_mem a hx),q_rest a]
  rw [←t]
  refine ⟨fun hx' => ?_,fun z' => hit_recovers ad c s m v z hx z' l'⟩
  by_contra no
  have other : M.mem (rest M (initial M h.v) x) (hit M X E ν F h) := by
    by_contra o
    apply k
    rw [cylinder,back_spec (rest_internal _ _),missing,clopenDiff_spec,tapeUnion_spec]
    exact ⟨hx,rest_mem a hx,fun y' => y'.elim no o⟩
  have comp : BlockInvariant M X E M.omega (ClopenDiff M (Part M X M.omega) Z) := by
    intro x' y' a' b' q
    rw [clopenDiff_spec,clopenDiff_spec,and_iff_right a',and_iff_right b',z _ _ a' b' q]
  exact ((clopenDiff_spec _ _ _).mp (hit_recovers ad c s m w comp hx other r')).2 hx'

theorem roster_null (ad : AD M) (p : Codes M X Dm C R)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν)
    {G : M.obj} (g : Roster M X Dm E ν G) :
    ∃ V, Event (piChart M X Dm M.omega) V ∧ read M ν V = M.empty ∧ Joins M G V := by
  obtain ⟨Y,y,j⟩ := event_join (fun i => (g.2 i).2.1)
  exact ⟨Y,y,null_cover ad p s (fun _ z => z) m (fun i => (g.2 i).2.1)
    (fun i => (g.2 i).2.2) y (fun _ z => (j _).mp z),j⟩

end IU8101.FO.Probability
