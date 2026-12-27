import LawBridge224
import IU221Compact
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}

def Sealed (M : Model.{u}) (I K : M.obj) :=
  ∀ r, IU222FO.Rows M I r → (∀ F, Head M I F →
    ∃ t, M.mem t K ∧ ∀ i, M.mem i F → IU222FO.row M t i = IU222FO.row M r i) → M.mem r K

def ImageOf (M : Model.{u}) (I e K : M.obj) (W : Real M) :=
  ∀ r, M.mem r K ↔ IU222FO.Rows M I r ∧
    ∃ x, ¬OpenAt W 0 x ∧ IU221FO.sample I e x = r

theorem image_closed {W : Real M} (q : Numbered M I e) (h : ImageOf M I e K W) :
    Sealed M I K := by
  intro r hr ext
  let C (n : N M) (x : Real M) := ¬stage W 0 n x ∧
    ∀ i, M.mem i I → ∀ k, cp (serial M e i) k < n →
      bit x (cp (serial M e i) k) = bit (IU222FO.row M r i) k
  have dC : ChoiceDef M C := by
    intro Γ A n x v u
    apply D.and (stageD (RV.const _) (Num.const _) v u).neg
    apply D.all
    apply D.imp ((V.last _).mem (V.const _))
    apply D.allN
    let k := Num.norm (V.last A.up)
    let p := (Num.norm ((V.const e).rd (V.last A))).up.cp k
    exact (p.lt v.up.up).imp ((bitD u.up.up p).eq
      (bitD (RV.view ((V.const r).rd (V.last A).up)) k))
  have aC : AntitoneR C := fun _ _ l _ u =>
    ⟨fun w => u.1 (stage_mono l _ w),fun i hi k hk => u.2 i hi k (tll hk l)⟩
  have lC : ∀ n, Local n (C n) := fun n x y t u =>
    ⟨fun w => u.1 (stageL W 0 n y x (fun i hi => (t i hi).symm) w),
      fun i hi k hk => (t _ hk).symm.trans (u.2 i hi k hk)⟩
  have sC (n) : ∃ x, C n x := by
    obtain ⟨F,s,fin,p⟩ := finite_preimage q n
    obtain ⟨t,ht,f⟩ := ext F ⟨s,fin⟩
    obtain ⟨_,x,u,rfl⟩ := (h t).mp ht
    refine ⟨x,fun w => u (stage_open _ w),fun i hi k hk => ?_⟩
    rw [← f i ((p _).mpr ⟨hi,llt (cpL _ _) hk⟩),sample_at hi,stripe_bit]
  obtain ⟨x,c⟩ := nested dC aC lC sC
  refine (h _).mpr ⟨hr,x,fun w => ?_,?_⟩
  · obtain ⟨n,v⟩ := (covered _ _ _).mp w
    exact (c n).1 v
  apply rows_eq (sample_rows _ _ _) hr
  intro i hi
  rw [sample_at hi]
  apply Real.by_bit
  intro k
  rw [stripe_bit]
  exact (c _).2 i hi k (next _)

theorem compact_rows (ad : AD M) (ci : CountableIn M I)
    {P : M.obj → Prop} (p : ∀ e, Region M (fun x => P (IU221FO.sample I e x)))
    (full : Typical M I P) :
    ∃ K, Sealed M I K ∧ Good M I K M.empty M.empty ∧ ∀ t, M.mem t K → P t := by
  obtain ⟨e,q⟩ := ci
  have c : CountableIn M I := ⟨e,q⟩
  have v : ¬Vanishes (fun x => P (IU221FO.sample I e x)) := by
    intro h
    have j := (sample_null ad q (P:=P) (p e)).mpr h
    have bad := typical_pair full (Q:=fun t => ¬P t) (Null.subset j (fun _ _ => not_not.mp))
    exact full_product c (Null.subset bad (fun _ _ _ w => w.2 w.1))
  obtain ⟨W,k,large,inside⟩ := inner ad (p e) v
  obtain ⟨K,h⟩ := event_set I (E:=fun r => ∃ x, ¬OpenAt W 0 x ∧ IU221FO.sample I e x = r)
    (by
      apply D.exR
      let x := RV.view (V.last (base M))
      exact ((openR W 0 x).neg).and ((sampleD x I e).eq (V.root M).up))
  refine ⟨K,image_closed q h,?_,?_⟩
  · intro bad
    rw [show diff M I M.empty = I from M.ext _ _ (fun i => by
      rw [diff_spec,and_iff_left (M.empty_spec i)])] at bad
    have z : Null M I (fun r => M.mem r K) := by
      apply Null.subset bad
      intro r hr u w
      have eq : splice M I M.empty M.empty r = r := by
        apply rows_eq (spliced _ _ _ _ _) hr
        intro i hi
        rw [splice_at hi,ite_eq_right (M.empty_spec _)]
      exact w (eq.symm ▸ u)
    have y := (sample_null ad q (P:=fun r => M.mem r K)
      (fun x => (sampleD x I e).mem (V.const _))).mp z
    exact ((large_iff _ _).mp large) ((y k).sub fun x u =>
      (h _).mpr ⟨sample_rows _ _ _,x,u,rfl⟩)
  intro t ht
  obtain ⟨_,x,u,rfl⟩ := (h t).mp ht
  exact inside _ u

end Joined224
