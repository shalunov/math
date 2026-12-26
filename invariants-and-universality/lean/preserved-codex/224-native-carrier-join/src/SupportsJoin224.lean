import PlacementsJoin224
open IU16410 IU823FO IU222FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {M : Model.{u}} {I J a b r i H L G T U f : M.obj}

open IU224 (orbit orbits space degrees)

def labels (M : Model.{u}) (j o : M.obj) :=
  IU224.onSet M (degrees M) fun d => ∃ y, M.mem y o ∧ read M y j = d

theorem label {j o d : M.obj} (hj : M.mem j J) (ho : M.mem o (orbits M J H)) :
    M.mem d (labels M j o) ↔ ∃ y, M.mem y o ∧ read M y j = d := by
  rw [labels,IU224.on_iff _ (p:=fun z => ∃ y, M.mem y o ∧ read M y j = z) (by fo)]
  refine ⟨And.right,fun a => ⟨?_,a⟩⟩
  obtain ⟨x,_,rfl⟩ := (IU224.orbits_mem _ _ _).mp ho
  obtain ⟨y,hy,rfl⟩ := a
  exact ((IU224.orbit_mem _ _ _ _).mp hy).1.1 _ hj

def FiniteOrbits (M : Model.{u}) (J H : M.obj) :=
  ∀ j, M.mem j J → ∃ F, FiniteIn M F ∧ ∀ k, M.mem k F ↔
    ∃ h, M.mem h H ∧ read M h j = k

theorem roster (act : IU224.Action M J H) (fin : FiniteOrbits M J H)
    {j o : M.obj} (hj : M.mem j J) (ho : M.mem o (orbits M J H)) :
    FiniteIn M (labels M j o) ∧ DegreeSet M (labels M j o) := by
  have l := fun d => label (d:=d) hj ho
  obtain ⟨x,hx,rfl⟩ := (IU224.orbits_mem _ _ _).mp ho
  obtain ⟨F,hF,s⟩ := fin j hj
  constructor
  · apply fin_image hF ((V.const x).rd (V.root M))
    intro d; rw [l]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨_,g,hg,e⟩ := (IU224.orbit_mem _ _ _ _).mp hy
      obtain ⟨h,hh,k⟩ := act.inv g hg
      exact ⟨_,(s _).mpr ⟨h,hh,rfl⟩,by
        rw [← e _ ((act.maps h hh).1 _ hj),(k _ hj).1]⟩
    rintro ⟨z,hz,rfl⟩
    obtain ⟨h,hh,rfl⟩ := (s _).mp hz
    obtain ⟨g,hg,w⟩ := act.inv _ hh
    refine ⟨IU224.along M J h x,(IU224.orbit_mem _ _ _ _).mpr
      ⟨IU224.along_maps (fun _ u => u) (act.maps h hh) hx,g,hg,?_⟩,
      IU224.along_read _ _ hj⟩
    intro i hi
    rw [IU224.along_read _ _ ((act.maps _ hg).1 _ hi),(w _ hi).1]
  intro d hd
  obtain ⟨y,hy,rfl⟩ := (l _).mp hd
  exact (degMap.mpr ((IU224.orbit_mem _ _ _ _).mp hy).1).2 _ hj

theorem supports (decomp : Unordered M) (ci : CountableIn M I) (cj : CountableIn M J)
    (ha : Rows M I a) (act : IU224.Action M J H) (fin : FiniteOrbits M J H)
    (hf : M.mem f (IU224.Witness M I G J H T)) {t : M.obj} (ht : M.mem t T) :
    ∃ O, (∀ j, M.mem j J → FiniteIn M (read M O j)) ∧
    Typical M I (fun r => ∀ j, M.mem j J → ∀ d,
      (M.mem d (labels M j (IU224.out M I G a f t r)) →
        Head M I (support M I a r d) ∧ ∀ i, M.mem i (support M I a r d) ↔
          M.mem i I ∧ IU224.leD M (read M (IU224.draw M I a r) i) d) ∧
      (M.mem d (read M O j) ↔
        (∃ y, M.mem y (IU224.out M I G a f t r) ∧ read M y j = d) ∧
          support M I a r d = M.empty)) := by
  let X₀ := space M I (degrees M)
  let Y := fun x => read M f (M.ordered t (orbit M I G x))
  let A := fun j => IU224.graph M X₀ fun x => labels M j (Y x)
  let W := IU224.graph M J A
  have v : V (base M) A := by
    apply IU224.graphV; unfold labels; apply IU224.setV; unfold Y; fo
    all_goals apply IU224.orbitV; fo
  have lookup (j) (hj : M.mem j J) (x) (hx : DegreesAt M I x) :
      read M (read M W j) x = labels M j (Y x) := by
    unfold W; rw [IU224.lookup v hj]
    apply IU224.lookup (X:=X₀)
    · unfold labels; apply IU224.setV; unfold Y; fo
      all_goals apply IU224.orbitV; fo
    exact (IU224.maps_iff _ _ _).mpr (degMap.mp hx)
  have out (x) (hx : DegreesAt M I x) : M.mem (Y x) (orbits M J H) :=
    ((IU224.maps_iff _ _ _).mp hf).1 _ ((IU224.cross_mem _ _ _ _).mpr
      ⟨ht,(IU224.orbits_mem _ _ _).mpr ⟨x,degMap.mp hx,rfl⟩⟩)
  obtain ⟨R,B,Z,k,p⟩ := decomp I J a W ci cj ha (by
    intro j hj x hx
    rw [lookup j hj x hx]
    exact roster act fin hj (out x hx))
  let old := fun j => if M.mem M.empty (read M R j) then
    Piece M a (read M B j) M.empty M.empty else M.empty
  have vo : V (base M) old := by unfold old Piece Output; fc
  refine ⟨array M J old,fun j hj => ?_,p.imp ?_⟩
  · rw [array_read (array_spec vo) hj]
    unfold old; split
    next h => exact ((k j hj).2 _ h).2.1 _ (draw_degrees _ _ _ _) |>.1
    exact empty_fin _
  intro r hr z j hj d
  have q := z j hj
  have w : Output M I a (read M W j) r = labels M j (IU224.out M I G a f t r) := by
    unfold IU224.out; rw [sameDraw ha hr]; exact lookup j hj _ (draw_degrees _ _ _ _)
  have ho : M.mem (IU224.out M I G a f t r) (orbits M J H) := by
    unfold IU224.out; rw [sameDraw ha hr]; exact out _ (draw_degrees _ _ _ _)
  have get (h : M.mem d (Output M I a (read M W j) r)) :
      M.mem (support M I a r d) (read M R j) := by
    obtain ⟨F,hF,u⟩ := (q.1 d).mp h
    rwa [exact_unique (support_spec _ _ _ _ _) (((q.2.2 F hF).2 _).mp u).2]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (roster act fin hj ho).2 _ h
    rw [← w] at h
    exact ⟨((k j hj).2 _ (get h)).1,(marks ha hr
      ((IU224.deg_mem _).mpr ⟨x,hx.symm⟩)).mp (support_spec _ _ _ _ _)⟩
  rw [array_read (array_spec vo) hj,← label hj ho,← w]
  have e : draw M M.empty a M.empty = draw M M.empty a r :=
    draw_congr (fun i h => (M.empty_spec _ h).elim)
  unfold old; split
  next h =>
    unfold Piece Output
    rw [e]
    refine ((q.2.2 _ h).2 d).trans (and_congr_right fun _ => ?_)
    exact ⟨fun u => exact_unique (support_spec _ _ _ _ _) u,
      fun u => u ▸ support_spec _ _ _ _ _⟩
  next h =>
    exact ⟨fun u => (M.empty_spec _ u).elim,fun ⟨u,v⟩ => (h (v ▸ get u)).elim⟩

end Joined224
