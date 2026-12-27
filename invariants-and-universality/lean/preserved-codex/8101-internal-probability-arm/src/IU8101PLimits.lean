import IU8101POpen
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I J μ ν G E F : M.obj}

def Falls (M : Model.{u}) (G E : M.obj) :=
  ∀ x, M.mem x E ↔ ∀ i : N M, M.mem x (read M G i.v)

def UpLimit (M : Model.{u}) (G E : M.obj) := Increasing M G ∧ Joins M G E
def DownLimit (M : Model.{u}) (G E : M.obj) := Decreasing M G ∧ Falls M G E

theorem pi_mono (p : Codes M X Dm C R) (a : M.sub I M.omega)
    (m : ChartLaw (piChart M X Dm I) ν) (e : Event (piChart M X Dm I) E)
    (f : Event (piChart M X Dm I) F) (sub : M.sub E F) : M.sub (read M ν E) (read M ν F) := by
  have t := pi_diff p a m f e sub
  rw [t,cutAdd_comm (m.cuts _ (diff_event f e)) (m.cuts _ e)]
  exact cut_add_increasing (m.cuts _ e) (m.cuts _ (diff_event f e))

theorem back_up {H W : M.obj} {f : M.obj → M.obj} (v : Internal M f)
    (b : ∀ i : N M, read M H i.v = back M W f (read M G i.v)) (l : UpLimit M G E) :
    UpLimit M H (back M W f E) := by
  constructor
  · intro i j h z
    rw [b,b,back_spec v,back_spec v]
    exact fun t => ⟨t.1,l.1 i j h _ t.2⟩
  intro z
  rw [back_spec v,l.2]
  simp only [b,back_spec v]
  exact ⟨fun ⟨u,i,h⟩ => ⟨i,u,h⟩,fun ⟨i,u,h⟩ => ⟨u,i,h⟩⟩

theorem back_down {H W : M.obj} {f : M.obj → M.obj} (v : Internal M f)
    (b : ∀ i : N M, read M H i.v = back M W f (read M G i.v)) (l : DownLimit M G E) :
    DownLimit M H (back M W f E) := by
  constructor
  · intro i j h z
    rw [b,b,back_spec v,back_spec v]
    exact fun t => ⟨t.1,l.1 i j h _ t.2⟩
  intro z
  rw [back_spec v,l.2]
  simp only [b,back_spec v]
  exact ⟨fun t i => ⟨t.1,t.2 i⟩,fun t => ⟨(t 0).1,fun i => (t i).2⟩⟩

theorem pi_limits (ad : AD M) (p : Codes M X Dm C R)
    (s : Supplied M X Dm μ) (a : M.sub I M.omega) (m : ProductLaw M X Dm μ I ν)
    (g : ∀ i : N M, Event (piChart M X Dm I) (read M G i.v))
    (e : Event (piChart M X Dm I) E) :
    (UpLimit M G E → ∀ y, M.mem y (read M ν E) ↔ ∃ i : N M, M.mem y (read M ν (read M G i.v))) ∧
    (DownLimit M G E → ∀ c, M.mem c (NumberCuts M) → (∀ i : N M, M.sub c (read M ν (read M G i.v))) →
      M.sub c (read M ν E)) := by
  rw [product_unique p a m (product_law ad p s a)]
  let f := projection M X Dm C I
  let W := supported M X Dm C
  let H := tab M M.omega fun i => back M W f (read M G i)
  have v : Internal M f := proj_internal X Dm C I
  have t := tab_spec M.omega (backV v W ((V.const G).rd (V.root M)))
  have r (i : N M) : read M H i.v = back M W f (read M G i.v) := t.2 _ i.ok
  have b : IU882.Maps M M.omega (ActualBorel M) H := by
    refine ⟨t.1,fun i hi => ?_⟩
    rw [r ⟨i,hi⟩];exact proj_native p a (g ⟨i,hi⟩)
  let L := joint M (bank M X Dm C μ)
  have q : BorelProbability M L := (bank_rows p s).law ad
  have l (i : N M) : read M (Values M L H) i.v = read M (arrayLaw M X Dm C μ I) (read M G i.v) := by
    rw [values_read,r,array_read C μ (g i)]
  rw [array_read C μ e]
  constructor
  · intro h y
    have u := back_up v r h
    have w := probability_continuity_below q H _ b (proj_native p a e) u.1 u.2
    have z := probability_values_maps q b
    constructor
    · intro hy
      have k : M.mem (UnionValues M (Values M L H)) (NumberCuts M) := by
        apply lowerCut_union
        exact fun i => z.2 _ i.ok
      obtain ⟨i,d⟩ := (unionValues_spec _ _).mp (w.2.2 _ k
        (fun i _ y' => (unionValues_spec _ _).mpr ⟨i,y'⟩) _ hy)
      exact ⟨i,by rwa [l] at d⟩
    rintro ⟨i,o⟩
    exact w.2.1 i _ (by rwa [l])
  intro h c k d
  have y := back_down v r h
  have w := probability_continuity_above q bounded_cut_cancel H _ b (proj_native p a e) y.1 y.2
  exact w.2.2 c k (fun i => by rw [l];exact d i)

end IU8101.FO.Probability
