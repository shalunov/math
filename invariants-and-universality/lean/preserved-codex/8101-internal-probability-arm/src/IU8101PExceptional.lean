import IU8101PWitnesses
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R E μ ν W O Z L B F P : M.obj} {h : N M}

theorem outside_hit_null (ad : AD M) (c : CBER M X Dm C R E)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν)
    (w : Witnesses M X Dm ν Z L O) (i h : N M) :
    read M ν (ClopenDiff M (read M L i.v) (cylinder M X (initial M h.v) (hit M X E ν L h))) = M.empty := by
  have p := c.codes
  have a := prefix_sub h
  have d := cylinder_event a (hit_event ad c s m w h).1
  have e := (w.2.2.1 i).1.1
  have f := diff_event e d
  apply all_frozen_null ad p s a m f
  intro x hx
  by_cases b : M.mem x (hit M X E ν L h)
  · have y : frozen M X (initial M h.v) (ClopenDiff M (read M L i.v)
        (cylinder M X (initial M h.v) (hit M X E ν L h))) x = M.empty := by
      apply M.ext
      intro z
      rw [frozen_spec,clopenDiff_spec,cylinder,back_spec (rest_internal _ _)]
      exact iff_of_false (fun q => q.2.2 ⟨(patch_any a q.1 hx).1,by rw [(patch_any a q.1 hx).2];exact b⟩)
        (M.empty_spec _)
    rw [y,m.1.empty]
  have j : read M ν (frozen M X (initial M h.v) (read M L i.v) x) = M.empty := by
    by_contra k
    have u := (good_spec _ _ _ _ _).mpr ⟨hx,(positive_iff _).mpr k⟩
    exact b ((hit_spec _ _ _ _ _ _).mpr ⟨i,(goodClass_spec _ _ _ _ _ _).mpr ⟨hx,x,hx,rfl,u⟩⟩)
  apply pi_null_sub p (fun _ u => u) m.1 (frozen_event p a f hx) (frozen_event p a e hx) _ j
  intro z
  rw [frozen_spec,frozen_spec,clopenDiff_spec]
  exact fun v => ⟨v.1,v.2.1⟩

theorem outside_hit_cover (ad : AD M) (c : CBER M X Dm C R E)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν)
    (w : Witnesses M X Dm ν Z L O) (h : N M) :
    ∃ N, Event (piChart M X Dm M.omega) N ∧ read M ν N = M.empty ∧
      ∀ x, M.mem x Z → ¬ M.mem x (cylinder M X (initial M h.v) (hit M X E ν L h)) → M.mem x N := by
  let Y := cylinder M X (initial M h.v) (hit M X E ν L h)
  have y : Event (piChart M X Dm M.omega) Y :=
    cylinder_event (prefix_sub h) (hit_event ad c s m w h).1
  let G := tab M M.omega fun i => ClopenDiff M (read M L i) Y
  have r (i : N M) : read M G i.v = ClopenDiff M (read M L i.v) Y :=
    (tab_spec _ (vClopenDiff ((V.const L).rd (V.root M)) (V.const Y))).2 _ i.ok
  have g (i : N M) : Event (piChart M X Dm M.omega) (read M G i.v) := by
    rw [r];exact diff_event (w.2.2.1 i).1.1 y
  obtain ⟨Vx,v,j⟩ := event_join g
  have z := null_cover ad c.codes s (fun _ u => u) m g
    (fun i => by rw [r];exact outside_hit_null ad c s m w i h) v (fun _ u => (j _).mp u)
  obtain ⟨D,d,q,b⟩ := w.2.2.2
  let N := TapeUnion M Vx D
  have n : Event (piChart M X Dm M.omega) N := by
    have u := test_or (test_of_borel (C:=piChart M X Dm M.omega)
      ((V.root M).mem (V.const Vx)) v.2) (test_of_borel ((V.root M).mem (V.const D)) d.2)
    exact ⟨fun _ t => ((tapeUnion_spec _ _ _).mp t).elim (v.1 _) (d.1 _),
      (u.congr (fun _ => (tapeUnion_spec _ _ _).symm)).borel⟩
  refine ⟨N,n,?_,?_⟩
  · have eq : ClopenDiff M N Vx = ClopenDiff M D Vx := M.ext _ _ fun x => by
      unfold N
      rw [clopenDiff_spec,clopenDiff_spec,tapeUnion_spec]
      tauto
    rw [pi_diff c.codes (fun _ u => u) m.1 n v (fun _ u => (tapeUnion_spec _ _ _).mpr (.inl u)),eq,
      drop_null c.codes (fun _ u => u) m.1 d v z,z,q,cut_add_zero (numerical_zero M)]
  intro x hx k
  apply (tapeUnion_spec _ _ _).mpr
  by_cases a : M.mem x D
  · exact .inr a
  obtain ⟨i,t⟩ := b _ hx a
  exact .inl ((j _).mpr ⟨i,by rw [r,clopenDiff_spec];exact ⟨t,k⟩⟩)

theorem union_event {A : Chart M} (e : Event A Z) (f : Event A B) :
    Event A (TapeUnion M Z B) := by
  have u := test_or (test_of_borel (C:=A) ((V.root M).mem (V.const Z)) e.2)
    (test_of_borel ((V.root M).mem (V.const B)) f.2)
  exact ⟨fun _ t => ((tapeUnion_spec _ _ _).mp t).elim (e.1 _) (f.1 _),
    (u.congr (fun _ => (tapeUnion_spec _ _ _).symm)).borel⟩

theorem union_null (p : Codes M X Dm C R) (m : ChartLaw (piChart M X Dm M.omega) ν)
    (e : Event (piChart M X Dm M.omega) Z) (f : Event (piChart M X Dm M.omega) B)
    (z : read M ν Z = M.empty) (b : read M ν B = M.empty) :
    read M ν (TapeUnion M Z B) = M.empty := by
  have eq : ClopenDiff M (TapeUnion M Z B) Z = ClopenDiff M B Z := M.ext _ _ fun x => by
    rw [clopenDiff_spec,clopenDiff_spec,tapeUnion_spec]
    tauto
  rw [pi_diff p (fun _ u => u) m (union_event e f) e (fun _ u => (tapeUnion_spec _ _ _).mpr (.inl u)),eq,
    drop_null p (fun _ u => u) m f e z,z,b,cut_add_zero (numerical_zero M)]

def missing (M : Model.{u}) (X E ν L F : M.obj) (h : N M) :=
  ClopenDiff M (Part M X (initial M h.v)) (TapeUnion M (hit M X E ν L h) (hit M X E ν F h))

theorem missing_small (ad : AD M) (c : CBER M X Dm C R E)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν)
    (v : Witnesses M X Dm ν Z L O) (w : Witnesses M X Dm ν (ClopenDiff M (Part M X M.omega) Z) F P) (h : N M) :
    Event (piChart M X Dm (initial M h.v)) (missing M X E ν L F h) ∧
    BlockInvariant M X E (initial M h.v) (missing M X E ν L F h) ∧
    read M ν (cylinder M X (initial M h.v) (missing M X E ν L F h)) = M.empty := by
  obtain ⟨a,b⟩ := hit_event ad c s m v h
  obtain ⟨d,e⟩ := hit_event ad c s m w h
  have y := diff_event (whole_event _ _ _) (union_event a d)
  refine ⟨y,?_,?_⟩
  · intro x z hx hz g
    rw [missing,clopenDiff_spec,clopenDiff_spec,tapeUnion_spec,tapeUnion_spec,
      and_iff_right hx,and_iff_right hz,b x z hx hz g,e x z hx hz g]
  obtain ⟨A',u,r,i⟩ := outside_hit_cover ad c s m v h
  obtain ⟨B',t,j,k⟩ := outside_hit_cover ad c s m w h
  apply pi_null_sub c.codes (fun _ l => l) m.1 (cylinder_event (prefix_sub h) y)
    (union_event u t) _ (union_null c.codes m.1 u t r j)
  intro x
  rw [cylinder,back_spec (rest_internal _ _),clopenDiff_spec,tapeUnion_spec,tapeUnion_spec]
  rintro ⟨hx,_,q⟩
  by_cases z : M.mem x Z
  · exact .inl (i x z (fun l => q (.inl ((back_spec (rest_internal _ _) _ _ _).mp l).2)))
  exact .inr (k x ((clopenDiff_spec _ _ _).mpr ⟨hx,z⟩)
    (fun l => q (.inr ((back_spec (rest_internal _ _) _ _ _).mp l).2)))

end IU8101.FO.Probability
