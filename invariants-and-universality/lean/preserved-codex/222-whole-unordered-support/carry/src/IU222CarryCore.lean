import IU222OrbitWords
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {F : N M → Real M → Real M} {E : Real M}

def Clear (F : N M → Real M → Real M) (E r : Real M) :=
  ∀ w n, ¬ AllOpen E (follow F w n r)

theorem clearD (d : Signals M F) (E : Real M) : Region M (Clear F E) := by
  intro Γ A r v
  apply D.allN; apply D.allN
  exact (allOpenD (RV.const _) (followD d (Num.norm (V.last A)).up
    (Num.norm (V.last _)) v.up.up)).neg

theorem clear_good (d : Signals M F) {r : Real M} (h : Clear F E r) : ¬AllOpen E r := by
  simpa only [follow_zero d] using h 0 0

theorem clear_step (d : Signals M F) {r : Real M} (h : Clear F E r) (i : N M) :
    Clear F E (F i r) := by
  intro w n
  rw [← follow_cons d]
  exact h _ _

theorem follow_cont (d : Signals M F) (a : ∀ i, CofinalLevels (F i)) (w n : N M) :
    ∀ k, ∃ m, ∀ r s, Agree r s m → Agree (follow F w n r) (follow F w n s) k := by
  apply D.ind (r:=fun n => ∀ k, ∃ m, ∀ r s, Agree r s m →
    Agree (follow F w n r) (follow F w n s) k) _ _ _ n
  · apply D.allN; apply D.exN; apply allR; apply allR
    let i := (Num.norm (V.root M)).up.up.up.up
    let k := (Num.norm (V.last (base M))).up.up.up
    let m := (Num.norm (V.last (base M).up)).up.up
    let r := (RV.view (V.last (base M).up.up)).up
    let s := RV.view (V.last (base M).up.up.up)
    exact (agreeD r s m).imp (agreeD (followD d (Num.const _) i r)
      (followD d (Num.const _) i s) k)
  · exact fun k => ⟨k,fun r s h => by rwa [follow_zero d,follow_zero d]⟩
  intro i ih k
  obtain ⟨m,l,v⟩ := a (letter w i) k
  obtain ⟨u,c⟩ := ih m
  refine ⟨u,fun r s h => ?_⟩
  rw [follow_s d,follow_s d]
  exact ((v _ _).mpr (c r s h)).mono l

theorem follow_small (d : Signals M F) (a : ∀ i, CofinalLevels (F i)) (z : Small E)
    (k n : N M) : ∀ w, Thin (fun r => AllOpen E (follow F w n r)) k := by
  apply D.ind (r:=fun n => ∀ w, Thin (fun r => AllOpen E (follow F w n r)) k) _ _ _ n
  · apply D.allN
    apply thinD (Num.const _)
    exact allOpenD (RV.const _) (followD d (Num.norm (V.last (base M))).up.up
      (Num.norm (V.root M)).up.up.up (RV.view (V.last _)))
  · intro w
    exact ⟨E,z _,fun r u => (show AllOpen E r by simpa only [follow_zero d] using u) _⟩
  intro i ih w
  have u := cofinal_thin (a (lo w)) (fun r => d (Num.const _) r) (ih (hi w))
  apply u.sub
  intro r h
  rw [← follow_tail d]
  exact h

/-- One invariant Borel event shared by all internally finite words.
The displayed code is a countable intersection of countable unions of
closed sets. It describes the event itself, separately from its cover. -/
theorem clear_core (ad : AD M) (d : Signals M F) (a : ∀ i, CofinalLevels (F i))
    (z : Small E) :
    AE M (Clear F E) ∧ ConullOn (Clear F E) ∧
    (∃ W : Real M, ∀ r, Clear F E r ↔ ∀ i, ∃ k, ¬OpenAt W (cp i k) r) ∧
    ∀ r, Clear F E r → ¬ AllOpen E r ∧ ∀ i, Clear F E (F i r) := by
  let B := fun i r => AllOpen E (follow F (lo i) (hi i) r)
  have b : ChoiceDef M B := fun i r => allOpenD (RV.const _) (followD d i.lo i.hi r)
  have t : Vanishes (fun r => ¬Clear F E r) := by
    intro k
    apply (thin_sum ad b (k:=k) (fun i => follow_small d a z _ _ _)).sub
    intro r h
    obtain ⟨w,v⟩ := not_forall.mp h
    obtain ⟨i,u⟩ := not_forall.mp v
    exact ⟨cp w i,by simp only [B,lo_cp,hi_cp]; exact not_not.mp u⟩
  refine ⟨(raw_law ad (clearD d E)).mpr t,conull_of_thin ad (clearD d E) t,?_,
    fun _ h => ⟨clear_good d h,clear_step d h⟩⟩
  let P := fun j r => OpenAt E (hi j) (follow F (lo (lo j)) (hi (lo j)) r)
  have h : ChoiceDef M P := fun i r => openD (RV.const _) i.hi
    (followD d i.lo.lo i.lo.hi r)
  obtain ⟨W,c⟩ := open_code h (by
    intro i r u
    obtain ⟨k,hk⟩ := openO E (hi i) _ u
    obtain ⟨m,hm⟩ := follow_cont d a (lo (lo i)) (hi (lo i)) k
    exact ⟨m,fun s e => hk _ (hm r s e)⟩)
  refine ⟨W,fun r => ?_⟩
  simp only [c,P,lo_cp,hi_cp]
  exact ⟨fun h i => not_forall.mp (h _ _),fun h w n => by
    have v := h (cp w n)
    simp only [lo_cp,hi_cp] at v
    exact not_forall.mpr v⟩

end IU222FO.Decode
