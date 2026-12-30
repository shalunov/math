import FirstJump.Scalar.Internal.Law

/-! Actual open codes for the forced-output laws. All external-facing
bounds below are stated in terms of the monograph's charge. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Scalar.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal.Rounding RR.Internal.Energy RR.Internal.Cubical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
variable {Γ : Type u} {A : Ctx M Γ} {i j k l : Γ → N M}
variable {a b c d e f g h m n p q r s t x y z u₀ v₀ : N M}
variable {X Y Z R T W V U : Real M}

open RR.Internal.Listing.Lottery (pile pileD copies_card pile_iff)
variable {P Q : Real M → Prop} {F G : N M → Prop} {i₀ j₀ k₀ l₀ : N M}


def Family (H : N M → N M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {j n : Γ → N M} {r : Γ → Real M},
    Num A j → Num A n → RV A r → D A (fun z => H (j z) (n z) (r z))

def Realizes (B : Real M) (H : N M → N M → Real M → Prop) :=
  ∀ j n R, stage B j (ev n) R ↔ H j n R

theorem realizes {H : N M → N M → Real M → Prop} (u : Family H)
    (l : ∀ j n, Local (ev n) (H j n)) (v : ∀ j m n, m ≤ n → ∀ R, H j m R → H j n R) :
    ∃ B, Realizes B H := by
  obtain ⟨B,w⟩ := mark_set (M:=M)
    (fun j z => ∃ n, lo z = ev n ∧ H j n (sample z)) (by
      apply D.exN
      let z := (Num.norm (V.root M)).up
      let i := Num.norm (V.last (base M))
      exact (z.hi.lo.eq (i.add i)).and (u z.lo i (sampleD z.hi)))
  refine ⟨B,fun j n R => ?_⟩
  constructor
  · rintro ⟨z,a,h,t⟩
    obtain ⟨i,e,x⟩ := (w _ _).mp h
    rw [e] at a
    have b : i ≤ n := (total _ _).resolve_right (fun g =>
      nlt a (trans (next _) (evlt g)))
    exact v _ _ _ b R (l _ _ _ R (by rw [← e];exact (sample_mem z).same t) x)
  intro x
  refine ⟨Cyl R (ev n),.inl (lo_tab _ _),(w _ _).mpr ⟨n,lo_tab _ _,?_⟩,own _ _⟩
  exact l _ _ R _ (agreeCyl (sample_mem _)) x

theorem realized_open {H : N M → N M → Real M → Prop} {B : Real M}
    (v : Realizes B H) (j : N M) (R : Real M) : OpenAt B j R ↔ ∃ n, H j n R := by
  constructor
  · intro h
    obtain ⟨n,l⟩ := (covered _ _ _).mp h
    exact ⟨n,(v _ _ _).mp (stage_mono (leP _ _) R l)⟩
  rintro ⟨n,l⟩
  exact stage_open R ((v _ _ _).mpr l)

def OneLaw (X U B : Real M) := Realizes B (fun j n => ForceOne X (stage U j n) n)
def TwoLaw (X Z U B : Real M) := Realizes B (fun j n => ForceTwo X Z (stage U j (ev n)) n)

theorem marginal_law (X U : Real M) : ∃ B, OneLaw X U B := by
  apply realizes
  · intro Γ A j n r i v w
    apply allR
    let y := RV.view (V.last A)
    exact (cellD (evenD w.up) (oddD w.up) (RV.const _) y v.up).imp
      (stageD (RV.const _) i.up v.up y)
  · exact fun _ _ => forceOneL _ _ _
  exact fun _ _ _ a _ h Y z => stage_mono a _ (h Y (cell_mono a z))

theorem joint_law (X Z U : Real M) : ∃ B, TwoLaw X Z U B := by
  apply realizes
  · intro Γ A j n r i v w
    apply allR;apply allR
    let y := (RV.view (V.last A)).up
    let z := RV.view (V.last A.up)
    let a := evenD w.up.up
    let b := oddD w.up.up
    exact (cellD a b (RV.const _) y v.up.up).imp
      ((cellD a b (RV.const _) z v.up.up).imp
        (stageD (RV.const _) i.up.up (v.add v).up.up (y.join z)))
  · exact fun _ _ => forceTwoL _ _ _ _
  exact fun _ _ _ a _ h Y W z t => stage_mono (sum_mono a a) _
    (h Y W (cell_mono a z) (cell_mono a t))

variable {B : Real M}

theorem OneLaw.charge_bound (v : OneLaw X U B) (j n : N M) :
    weight (pow n) (rank X n) ⊠ charge B j (ev n) ≤ scale (pow n) ⊠ charge U j n := by
  change weight _ _ ⊠ size (stage B j (ev n)) (ev n) ≤ _
  rw [show stage B j (ev n) = _ from funext fun R => propext (v j n R)]
  exact marginal_count (stageR U j n) X n

theorem TwoLaw.charge_bound (v : TwoLaw X Z U B) (l : rank X n ≤ rank Z n) (j : N M) :
    det (pow n) (rank X n) (rank Z n) ⊠ charge B j (ev n) ≤
    scale (pow n) ⊠ scale (pow n) ⊠ charge U j (ev n) := by
  change det _ _ _ ⊠ size (stage B j (ev n)) (ev n) ≤ _
  rw [show stage B j (ev n) = _ from funext fun R => propext (v j n R)]
  exact joint_count (stageR U j (ev n)) l

theorem OneLaw.exact (v : OneLaw X U B) (j : N M) (R : Real M) :
    OpenAt B j R ↔ ∀ Y, Graph (evenTape R) (oddTape R) X Y → OpenAt U j Y := by
  rw [realized_open v]
  constructor
  · rintro ⟨n,a⟩ Y w
    exact stage_open Y (a Y (w n))
  intro h
  let F := fun n Y => Cell (evenTape R) (oddTape R) X Y n → stage U j n Y
  have d : ChoiceDef M F := fun i y =>
    (cellD (RV.const _) (RV.const _) (RV.const _) y i).imp (stageD (RV.const _) (Num.const _) i y)
  have l (n) : Local n (F n) := fun Y Z a u w =>
    stageL _ _ _ _ _ a (u (by unfold Cell;rw [rank_agree a];exact w))
  apply RR.Internal.bounded_stage d l (fun _ _ b _ u w => stage_mono b _ (u (cell_mono b w)))
  intro Y
  by_cases a : Graph (evenTape R) (oddTape R) X Y
  · obtain ⟨n,m⟩ := (covered _ _ _).mp (h Y a)
    exact ⟨n,fun _ => m⟩
  obtain ⟨n,m⟩ := Classical.not_forall.mp a
  exact ⟨n,fun t => (m t).elim⟩

theorem TwoLaw.exact (v : TwoLaw X Z U B) (j : N M) (R : Real M) :
    OpenAt B j R ↔ ∀ Y W, Graph (evenTape R) (oddTape R) X Y →
      Graph (evenTape R) (oddTape R) Z W → OpenAt U j (join Y W) := by
  rw [realized_open v]
  constructor
  · rintro ⟨n,a⟩ Y W w z
    exact stage_open _ (a Y W (w n) (z n))
  intro h
  let E := evenTape R
  let F := oddTape R
  let L := fun n Y W => Cell E F X Y n → Cell E F Z W n → stage U j (ev n) (join Y W)
  let G := fun n Y => ∀ W, L n Y W
  have d : ChoiceDef M G := by
    intro Γ A i y a b
    apply allR
    let w := RV.view (V.last A)
    exact (cellD (RV.const _) (RV.const _) (RV.const _) b.up a.up).imp
      ((cellD (RV.const _) (RV.const _) (RV.const _) w a.up).imp
        (stageD (RV.const _) (Num.const _) (a.add a).up (b.up.join w)))
  have l (n) : Local n (G n) := fun Y V a u W w z =>
    stageL _ _ _ _ _ (RR.Internal.Listing.Lottery.Shift.Energy.join_agree a (fun _ _ => rfl))
      (u W (by unfold Cell;rw [rank_agree a];exact w) z)
  have g (n m : N M) (a : n ≤ m) (Y W : Real M) : L n Y W → L m Y W :=
    fun u w z => stage_mono (sum_mono a a) _ (u (cell_mono a w) (cell_mono a z))
  apply RR.Internal.bounded_stage d l (fun _ _ a Y u W => g _ _ a Y W (u W))
  intro Y
  have e : ChoiceDef M (fun n => L n Y) := fun i w =>
    (cellD (RV.const _) (RV.const _) (RV.const _) (RV.const _) i).imp
      ((cellD (RV.const _) (RV.const _) (RV.const _) w i).imp
        (stageD (RV.const _) (Num.const _) (i.add i) ((RV.const _).join w)))
  have k (n) : Local n (L n Y) := fun W V a u y z =>
    stageL _ _ _ _ _ (RR.Internal.Listing.Lottery.Shift.Energy.join_agree (fun _ _ => rfl) a)
      (u y (by unfold Cell;rw [rank_agree a];exact z))
  apply RR.Internal.bounded_stage e k (fun _ _ a W => g _ _ a Y W)
  intro W
  by_cases a : Graph E F X Y
  · by_cases b : Graph E F Z W
    · obtain ⟨n,m⟩ := (covered _ _ _).mp (h Y W a b)
      exact ⟨n,fun _ _ => stage_mono (leP _ _) _ m⟩
    obtain ⟨n,m⟩ := Classical.not_forall.mp b
    exact ⟨n,fun _ t => (m t).elim⟩
  obtain ⟨n,m⟩ := Classical.not_forall.mp a
  exact ⟨n,fun t => (m t).elim⟩

end FirstJump.Scalar.Internal
