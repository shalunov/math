import Cover843
import IURawComparisons842
open IU823FO IU16410 Classical
noncomputable section
namespace IU843FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
open IU842 (G NN Mass mass law sub allY fn members inverseImage bor rep prob lifted ontoCount)

theorem comparisons (ad : AD M) {Y q τ : M.obj} (hq : Maps M (C M) Y q)
    (hc : ontoCount M.omega Y q) (p : prob M.empty M.omega (allY Y) Y τ) :
    IU842.comparison M.empty M.omega (C M) Y q τ := by
  have c := IU842.printed_internal_raw_comparisons_8_4_2.{u}
  rw [IU842.printed_def] at c
  exact c M.obj M.empty M.omega (sameZF M) (sameAD ad) (C M) Y q τ
    (M.power_spec M.omega) ((maps842 _ _ _).mpr hq) hc p

/-- Exact required finite-dimensional law for the sampler, at ALL internal lengths. -/
def PrefixLaw (M : Model.{u}) (s m ρ : M.obj) :=
  ∀ i x a b r, M.mem i M.omega → IU842.cyl (C M) i x a → inverseImage s a b →
    G ρ a r → G m b r

theorem prefixes_to_completion (ad : AD M) {s m ρ : M.obj}
    (hs : Maps M (C M) (C M) s) (hm : Coin M m)
    (lr : law M.empty M.omega (bor M.omega (C M)) ρ) (eq : PrefixLaw M s m ρ) :
    ∃ U, IU842.completion M.empty M.omega (C M) ρ U ∧
      lifted M.empty M.omega (C M) (C M) s U m := by
  let h := sameZF M
  have fs := (maps842 _ _ _).mpr hs
  obtain ⟨U,cu⟩ := h.completedLaw (sameAD ad) (M.power_spec M.omega) lr
  obtain ⟨V,⟨lv,sv⟩,_⟩ := h.pushExists fs hm.1.1
  have uv : U = V := by
    apply h.cylDetermine (sameAD ad) (M.power_spec M.omega) cu.1 lv
    intro i x a r t ni ca ar at'
    obtain ⟨a',ca',_,ka⟩ := h.clopenCyl x ni (C M)
    have e : a' = a := h.cylUnique ca' ca
    subst a'
    obtain ⟨p,ap⟩ := lr.1.val (h.compactBorel ka)
    have ac := (cu.1.1.typed ar).1
    have rp := cu.1.1.unique ar (h.completionBorel lr cu ap) ac
    obtain ⟨b,ab⟩ := h.inverseExists fs a
    exact rp.trans (hm.1.1.1.unique (eq i x a b p ni ca ab ap) (sv.2 _ _ _ ab at')
      (IU842.ZF.invSub fs ab))
  exact ⟨U,cu,uv.symm ▸ sv⟩

theorem completed_event (ad : AD M) {s m ρ a b r : M.obj}
    (hs : Maps M (C M) (C M) s) (hm : Coin M m)
    (lr : law M.empty M.omega (bor M.omega (C M)) ρ) (eq : PrefixLaw M s m ρ)
    (ac : sub a (C M)) (ab : inverseImage s a b) :
    IU842.completed M.empty ρ a r ↔ G m b r := by
  let h := sameZF M
  obtain ⟨U,cu,su⟩ := prefixes_to_completion ad hs hm lr eq
  obtain ⟨p,ap⟩ := cu.1.1.val ac
  have comp := (h.brackets_iff_completed (h.borelField (C M)) lr ac).mp (cu.2 a p ap)
  have bp := su.2 _ _ _ ab ap
  constructor
  · intro e
    rw [h.completedUnique (h.borelField (C M)) lr ac e comp]
    exact bp
  · intro br
    rw [hm.1.1.1.unique br bp (hm.1.1.1.typed br).1]
    exact comp

def Bad (M : Model.{u}) (A g : M.obj) (h : Fn M) (D : M.obj) :=
  ∀ t, M.mem t D ↔ M.mem t A ∧ ¬ Bdd (digits M g t) h

theorem bad_exists (A g : M.obj) {h : Fn M} (ih : Inside h) :
    ∃ D, Bad M A g h D := by
  obtain ⟨s,hs⟩ := ih
  rw [← hs.fun_eq]
  apply sep A (p:=fun t => ¬ Bdd (digits M g t) (val M s))
  unfold Bdd digits
  fd

def BoundedClasses (M : Model.{u}) (q τ A g : M.obj) :=
  ∃ h : Fn M, Inside h ∧ ∃ D J, Bad M A g h D ∧ IU842.image q D J ∧ G τ J M.empty

theorem image_null {Y q s τ m D J F : M.obj}
    (hq : Maps M (C M) Y q) (hs : Maps M (C M) (C M) s) (hm : Coin M m)
    (lt : law M.empty M.omega (allY Y) τ)
    (im : IU842.image q D J)
    (push : ∀ a b r, inverseImage q J a → inverseImage s a b → G τ J r → G m b r)
    (f0 : G m F M.empty)
    (avoid : ∀ r, M.mem r (C M) → ¬ M.mem r F →
      ∀ t, M.mem t D → ¬ M.atPair q t (read M q (read M s r))) : G τ J M.empty := by
  let h := sameZF M
  have fq := (maps842 _ _ _).mpr hq
  have fs := (maps842 _ _ _).mpr hs
  obtain ⟨a,ja⟩ := h.inverseExists fq J
  obtain ⟨b,ab⟩ := h.inverseExists fs a
  obtain ⟨v,jv⟩ := lt.1.val (IU842.ZF.imageSub fq im)
  have bc := IU842.ZF.invSub fs ab
  have bf : sub b F := by
    intro r rb
    by_contra no
    have rc := bc r rb
    have sr := hs.read_spec rc
    have yr := hq.read_spec sr.1
    obtain ⟨x,rx,xa⟩ := (ab _).mp rb
    have eq := fs.unique rx ((edge842 _ _ _).mpr sr.2) rc
    subst x
    obtain ⟨y,xy,yj⟩ := (ja _).mp xa
    have ey := fq.unique xy ((edge842 _ _ _).mpr yr.2) sr.1
    subst y
    obtain ⟨t,td,tq⟩ := (im _).mp yj
    exact avoid r rc no t td ((edge842 _ _ _).mp tq)
  have bz := h.nullSub (h.fullField (C M)) hm.1.1 f0 bc bf
  exact hm.1.1.1.unique (push a b v ja ab jv) bz bc ▸ jv

/-- The represented calculation once an actual sampler agrees on cylinders.
This declaration has no raw-test hypothesis and is not the printed endpoint. -/
theorem bound_via_sampler (ad : AD M) {Y q τ s m ρ : M.obj}
    (hq : Maps M (C M) Y q) (hc : ontoCount M.omega Y q)
    (lt : law M.empty M.omega (allY Y) τ) (hm : Coin M m)
    (lr : law M.empty M.omega (bor M.omega (C M)) ρ)
    (repr : ∀ a r, G τ a r → ∃ A, inverseImage q a A ∧ IU842.completed M.empty ρ A r)
    (hs : Maps M (C M) (C M) s) (eq : PrefixLaw M s m ρ)
    (A g : M.obj) : BoundedClasses M q τ A g := by
  let z := sameZF M
  have fq := (maps842 _ _ _).mpr hq
  obtain ⟨h,ih,F,_,f0,ok⟩ := sample_envelope ad hq (onto842 hc) hs hm A g
  obtain ⟨D,hD⟩ := bad_exists A g ih
  obtain ⟨J,im,_⟩ := z.imageExists fq D
  refine ⟨h,ih,D,J,hD,im,image_null hq hs hm lt im ?_ f0 ?_⟩
  · intro a b r ja ab jr
    obtain ⟨a',ja',v⟩ := repr J r jr
    have e : a' = a := M.ext _ _ fun t => (ja' t).trans (ja t).symm
    subst a'
    exact (completed_event ad hs hm lr eq (IU842.ZF.invSub fq ja) ab).mp v
  · intro r hr hf t ht tq
    obtain ⟨ta,no⟩ := (hD t).mp ht
    exact no (ok r hr hf t ta tq)
end IU843FO
