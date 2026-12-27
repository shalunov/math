import IU8101PClass
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I J ν ξ ζ G E F H B : M.obj}

def Cell (M : Model.{u}) (Dm C I H : M.obj) (n : N M) :=
  ∀ x, M.mem x H → ∀ y, M.mem y H → ∀ i : N M, i < n →
    (M.mem i.v (pack M Dm C I x) ↔ M.mem i.v (pack M Dm C I y))

theorem cellD (Dm C I : M.obj) {H : Γ → M.obj} {n : Γ → N M} (h : V A H) (b : Num A n) :
    D A (fun t => Cell M Dm C I (H t) (n t)) := by
  apply D.all
  have x := V.last A
  apply D.imp (x.mem h.up)
  apply D.all
  have y := V.last A.up
  apply D.imp (y.mem h.up.up)
  apply D.allN
  have i := Num.norm (V.last A.up.up)
  exact (i.lt b.up.up.up).imp
    ((i.v.mem (packV (V.const _) (V.const _) (V.const _) x.up.up)).iff
      (i.v.mem (packV (V.const _) (V.const _) (V.const _) y.up)))

theorem cell_patch {n : N M} (a : Cell M Dm C I H n)
    {x y : M.obj} (hx : M.mem x H) (hy : M.mem y H) (z : M.obj) :
    TapePrefix M n (packed M Dm C M.omega (patch M I z x)) (packed M Dm C M.omega (patch M I z y)) := by
  intro i l
  have b := a x hx y hy i l
  rw [pack_bit,pack_bit,PackedBits,PackedBits] at b
  have e : M.mem i.v (pack M Dm C M.omega (patch M I z x)) ↔
      M.mem i.v (pack M Dm C M.omega (patch M I z y)) := by
    rw [pack_bit,pack_bit,PackedBits,PackedBits,(patch_spec _ _ _ _).2 _ (lo i).ok,
      (patch_spec _ _ _ _).2 _ (lo i).ok]
    by_cases h : M.mem (lo i).v I
    · rw [ite_eq_left h,ite_eq_left h,and_iff_right (lo i).ok,and_iff_right (lo i).ok]
      rwa [and_iff_right h,and_iff_right h] at b
    rw [ite_eq_right h,ite_eq_right h]
  unfold bit
  dsimp only [packed]
  simp only [e]
  split <;> simp_all only [ite_true,ite_false]

theorem patch_rest (a : Split M I J) {x : M.obj} (b : M.mem x (Part M X M.omega)) :
    patch M I (rest M J x) (rest M I x) = x := by
  apply On.ext (patch_spec _ _ _ _).1 ((mem_part _ _ _ _).mp b).1
  intro i hi
  rw [(patch_spec _ _ _ _).2 i hi]
  by_cases u : M.mem i I
  · rw [ite_eq_left u,(rest_spec _ _ _).2 _ u]
  rw [ite_eq_right u,(rest_spec _ _ _).2 _ ((a.2 _).mpr ⟨hi,u⟩)]

theorem cell_portion (a : Split M I J) (p : Codes M X Dm C R)
    (b : Event (piChart M X Dm I) H) {x : M.obj} (hx : M.mem x H)
    {n : N M} (u : Cell M Dm C I H n) (l : TapeLocal M E n) :
    let Y := back M (Part M X M.omega) (pack M Dm C M.omega) E
    portion M X I H Y = cross M X I J H (sectionAt M X I J Y x) := by
  have v : Internal M (pack M Dm C M.omega) := (pi_stream p _).defn
  apply M.ext
  intro z
  rw [portion_spec,cross_spec,←and_assoc]
  apply and_congr_right
  rintro ⟨hz,hr⟩
  have w := rest_mem (tail_sub a) hz
  rw [section_spec,back_spec v,back_spec v,and_iff_right hz,and_iff_right w,
    and_iff_right (join_product a (b.1 _ hx) w).1]
  have o := l _ _ (cell_patch u hr hx (rest M J z))
  rwa [patch_rest a hz] at o

def BitHead (M : Model.{u}) (X Dm C I : M.obj) (i : N M) :=
  Chart.part M (Part M X I) (fun x => M.mem i.v (pack M Dm C I x))

theorem bit_head_spec (X Dm C I : M.obj) (i : N M) (x : M.obj) :
    M.mem x (BitHead M X Dm C I i) ↔ M.mem x (Part M X I) ∧ M.mem i.v (pack M Dm C I x) :=
  Chart.part_spec ((V.const _).mem (packV (V.const _) (V.const _) (V.const _) (V.root M))) _

theorem bit_split (p : Codes M X Dm C R) (b : Event (piChart M X Dm I) H)
    {i : N M} (u : Cell M Dm C I H i) :
    ∃ T, Event (piChart M X Dm I) T ∧ M.sub T H ∧
      Cell M Dm C I T (S i) ∧ Cell M Dm C I (ClopenDiff M H T) (S i) := by
  let T := TapeMeet M H (BitHead M X Dm C I i)
  have h (x : M.obj) : M.mem x T ↔ M.mem x H ∧ M.mem i.v (pack M Dm C I x) :=
    (tapeMeet_spec _ _ _).trans (and_congr_right fun k =>
      (bit_head_spec _ _ _ _ _ _).trans (and_iff_right (b.1 _ k)))
  refine ⟨T,event_meet b (event_cut ((pi_stream p I).bits i)),fun x e => ((h x).mp e).1,?_,?_⟩
  · intro x hx y hy j k
    obtain ⟨r,s⟩ := (h _).mp hx
    obtain ⟨t,v⟩ := (h _).mp hy
    rcases ltS.mp k with rfl|w
    · exact iff_of_true s v
    exact u x r y t _ w
  intro x hx y hy j k
  obtain ⟨r,s⟩ := (clopenDiff_spec _ _ _).mp hx
  obtain ⟨t,v⟩ := (clopenDiff_spec _ _ _).mp hy
  rcases ltS.mp k with rfl|w
  · exact iff_of_false (fun z => s ((h _).mpr ⟨r,z⟩)) (fun z => v ((h _).mpr ⟨t,z⟩))
  exact u x r y t _ w

end IU8101.FO.Probability
