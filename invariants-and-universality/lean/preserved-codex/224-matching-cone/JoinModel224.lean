import Block224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
variable {E o y F : M.obj}
open IU224 (Action Preserves Layout UF Witness orbits out)
variable {i j t v s w p q h B C : M.obj}
variable {n k l : N M} {A₀ Δ Z : M.obj}

variable {x : M.obj}
def BelowReal (M : Model.{u}) (d : M.obj) (z : Real M) :=
  ∃ t : Real M, degree t = d ∧ TLe t z

theorem below_degree (x y : Real M) : BelowReal M (degree x) y ↔ TLe x y :=
  ⟨fun ⟨_,e,h⟩ => ((degree_eq _ _).mp e).2.trans h,fun h => ⟨x,rfl,h⟩⟩

theorem below_ext {a b : M.obj} (u : ∃ x : Real M, degree x = a) (v : ∃ x : Real M, degree x = b)
    (h : ∀ r, BelowReal M a r ↔ BelowReal M b r) : a = b := by
  obtain ⟨x,rfl⟩ := u
  obtain ⟨y,rfl⟩ := v
  simp only [below_degree] at h
  exact (degree_eq _ _).mpr ⟨(h _).mpr (TLe.refl _),(h _).mp (TLe.refl _)⟩

def Joins (M : Model.{u}) (A₀ K Δ b x y : M.obj) :=
  ∀ j, M.mem j K → ∀ z, BelowReal M (read M y j) z ↔
    TLe (IU222FO.row M b j) z ∧
    ∀ i, M.mem i A₀ → read M Δ i = j → BelowReal M (read M x i) z

def Legal (M : Model.{u}) (A₀ Δ a b : M.obj) :=
  ∀ i, M.mem i A₀ → TLe (IU222FO.row M a i) (IU222FO.row M b (read M Δ i))

theorem mixing_read (hj : M.mem j J) (L b w r : M.obj) :
    read M (mix M J L b w r) j =
      if M.mem j L then read M w j else degree (X M b r j) :=
  array_read (array_spec (f:=fun i => if M.mem i L then read M w i else degree (X M b r i))
    (by unfold X IU222FO.row; fc)) hj

theorem mixing_ok (d : DegreesAt M L w) (J b r : M.obj) : DegreesAt M J (mix M J L b w r) := by
  have h : ArrayOf M J (fun i => if M.mem i L then read M w i else degree (X M b r i))
      (mix M J L b w r) := array_spec (by unfold X IU222FO.row; fc)
  refine ⟨fun z => (h z).trans (exists_congr fun i => and_congr_right fun hi =>
    by rw [array_read h hi]),fun j hj => ?_⟩
  rw [mixing_read hj]
  split
  next a => exact d.2 _ a
  exact ⟨_,rfl⟩

theorem noise_joins (q : Numbered M I e) (a₀ : Allocation M I G J H A₀ K Δ)
    (w : M.obj) (h : ∀ i, M.mem i A₀ → ∀ z, TLe (IU222FO.row M b (read M Δ i)) z →
      (BelowReal M (read M x i) z ↔ TLe (IU222FO.row M r i) z)) :
    Joins M A₀ K Δ b x (mix M J (diff M J K) b w (mixNoise M K e A₀ Δ r)) := by
  intro j hj z
  have ne : ¬M.mem j (diff M J K) := fun a => ((diff_spec _ _ _ _).mp a).2 hj
  rw [mixing_read (a₀.2.1 j hj),ite_eq_right ne,below_degree,X]
  constructor
  · intro l
    have p := (join_l _ _).trans l
    refine ⟨p,fun i hi a => (h i hi z (by rw [a]; exact p)).mpr ?_⟩
    exact (noise_lub q a₀ hj r z).mp ((join_r _ _).trans l) _ ((in_fiber _).mpr ⟨hi,a⟩)
  rintro ⟨l,f⟩
  apply join_le l
  apply (noise_lub q a₀ hj r z).mpr
  intro i hi
  obtain ⟨u,v⟩ := (in_fiber _).mp hi
  exact (h i u z (by rw [v]; exact l)).mp (f _ u v)

theorem draw_joins (q : Numbered M I e) (a₀ : Allocation M I G J H A₀ K Δ)
    (leg : Legal M A₀ Δ a b) (w r : M.obj) :
    Joins M A₀ K Δ b (draw M I a r) (mix M J (diff M J K) b w (mixNoise M K e A₀ Δ r)) := by
  apply noise_joins q a₀
  intro i hi z u
  rw [array_read (drawn _ _ _ _) (a₀.1 _ hi),below_degree]
  exact ⟨fun h => (join_r _ _).trans h,join_le ((leg _ hi).trans u)⟩

theorem any_joins (ad : AD M) (q : Numbered M I e) (a₀ : Allocation M I G J H A₀ K Δ)
    (dx : DegreesAt M I x) (w b : M.obj) :
    ∃ t, Joins M A₀ K Δ b x (mix M J (diff M J K) b w t) := by
  obtain ⟨B,u⟩ := seeds ad q dx
  let r := rowsOf M I (fun i => IU821FO.entry M B (serial M e i))
  have dr : RV (base M) (fun i => IU821FO.entry M B (serial M e i)) :=
    entryD (V.const B) (Num.norm ((V.const e).rd (V.root M)))
  refine ⟨_,noise_joins (r:=r) q a₀ w ?_⟩
  intro i hi z _
  unfold r
  rw [row_rowsOf dr (a₀.1 _ hi),← u _ (a₀.1 _ hi),below_degree]

end Joined224
