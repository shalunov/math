import IU221DoubleCount
open IU16410 IU823FO IU821FO IU222FO
noncomputable section
namespace IU221FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}
variable {I e a Y F H : M.obj}


def BinaryD (M : Model.{u}) (P : Real M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x y : Γ → Real M}, RV A x → RV A y →
    D A (fun t => P (x t) (y t))

def MapD (M : Model.{u}) (L : Real M → Real M → Real M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x y : Γ → Real M}, RV A x → RV A y →
    RV A (fun t => L (x t) (y t))

variable {n b k : N M} {P Q : Real M → Real M → Prop} {B : Real M → Prop}

theorem BinaryD.sectionR (d : BinaryD M P) (x : Real M) : Region M (P x) :=
  fun v => d (RV.const _) v

theorem secD (d : BinaryD M P) (n : N M) :
    SeqDef M (fun x => slice (P (unword x)) n) := by
  intro Γ A i j u v
  apply D.exR
  let r := RV.view (V.last A)
  exact (v.up.eq (cylD r (Num.const _))).and (d (unwordD u.up) r)

theorem hitLevel {w : N M} (h : slice B n w) : Level n w :=
  h.elim fun x t => ⟨x,t.1⟩

theorem lev_round {w : N M} (h : Level n w) : w = Cyl (unword w) n := by
  obtain ⟨x,rfl⟩ := h
  exact cyl_eq (agreeCyl (unword_cyl _))

theorem lev_agree {w v : N M} (h : Level n w) (k : Level n v)
    (e : Agree (unword w) (unword v) n) : w = v :=
  (lev_round h).trans ((cyl_eq e).trans (lev_round k).symm)

theorem cyl_agree {a b : Real M} (h : Cyl a n = Cyl b n) : Agree a b n :=
  agreeCyl (by rw [h]; exact own _ _)

theorem at_word {w : N M} (h : slice B n w) (l : Local n B) :
    B (unword w) := by
  obtain ⟨x,rfl,g⟩ := h
  exact l _ _ (agreeCyl (unword_cyl _)) g

theorem average (ad : AD M) (d : Region M B) (t : Local n B)
    (p : BinaryD M P) (q : BinaryD M Q) (xloc : ∀ x, Local n (P x))
    (lower : ∀ u, B u → pow n ≤ stretch (size (P u) n) b)
    (upper : ∀ z, stretch (size (Q z) n) k ≤ pow n)
    {L R : Real M → Real M → Real M} (l : MapD M L) (r : MapD M R)
    (ok : ∀ u x z, B u → P u x → Agree (L u x) z n → Q z (R u x))
    (inj : ∀ u x v y, Agree (L u x) (L v y) n → Agree (R u x) (R v y) n →
      Agree u v n ∧ Agree x y n) :
    stretch (size B n) k ≤ stretch (pow n) b := by
  apply double_count (n:=n) (b:=b) (k:=k) (P:=fun x => slice (P (unword x)) n)
    (Q:=fun x => slice (Q (unword x)) n) ad (slice_local d n) (size_card d n) (secD p n) (secD q n)
    (L:=fun u x => Cyl (L (unword u) (unword x)) n)
    (R:=fun u x => Cyl (R (unword u) (unword x)) n)
  · intro u hu
    exact (embeds_iff (level_count _) (copy_count (slice_local (p.sectionR _) n)
      (size_card (p.sectionR _) n) b)).mpr (lower _ (at_word hu t))
  · intro u _
    exact (embeds_iff (copy_count (slice_local (q.sectionR _) n)
      (size_card (q.sectionR _) n) k) (level_count _)).mpr (upper _)
  · exact fun a b => cylD (l (unwordD a) (unwordD b)) (Num.const _)
  · exact fun a b => cylD (r (unwordD a) (unwordD b)) (Num.const _)
  · intro u x hu hx
    exact ⟨⟨_,rfl⟩,_,rfl,ok _ _ _ (at_word hu t) (at_word hx (xloc _))
      (agreeCyl (unword_cyl _))⟩
  · intro u x v y hu hx hv hy e f
    obtain ⟨a,b⟩ := inj _ _ _ _ (cyl_agree e) (cyl_agree f)
    exact ⟨lev_agree (hitLevel hu) (hitLevel hv) a,lev_agree (hitLevel hx) (hitLevel hy) b⟩

end IU221FO
