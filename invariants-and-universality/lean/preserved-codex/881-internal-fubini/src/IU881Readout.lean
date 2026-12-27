import IU881Labels
/-! A genuine internal real at each label. Its bits and their
negations have open certificates on the closed domain. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

open IU821FO
variable {p x y c U C : Real M} {G B : M.obj}

def labelSet (C x : Real M) :=
  cut M M.omega fun t => OpenAt C (cp (S (asN M t)) 1) x

theorem label_mem (C x : Real M) (t : M.obj) :
    M.mem t (labelSet C x) ↔ M.mem t M.omega ∧ OpenAt C (cp (S (asN M t)) 1) x :=
  mem_cut _ (openD (RV.const _) ((Num.norm (V.root _)).s.cp (Num.const _)) (RV.const _)) _

def picture (C x : Real M) : Real M := ⟨labelSet C x,fun _ h => ((label_mem C x _).mp h).1⟩

theorem pictureV (u : RV A r) (v : RV A s) : RV A fun t => picture (r t) (s t) :=
  vcut (V.const _) (openD u.up ((Num.norm (V.last _)).s.cp (Num.const _)) v.up)

theorem picture_eq (e : showsName C x y) : picture C x = y := by
  apply Real.by_mem; intro i
  change M.mem i.v (labelSet C x) ↔ _
  rw [label_mem,asN_v,and_iff_right i.ok,e,is_bit]

def imageAt (M : Model.{u}) (B : M.obj) (n : N M) (x : Real M) :=
  picture (IU821FO.entry M B n) x

theorem imageV (B : M.obj) (a : Num A i) (u : RV A r) :
    RV A fun t => imageAt M B (i t) (r t) :=
  pictureV (entryD (V.const _) a) u

theorem liveD' (G B : M.obj) (a : Num A i) (u : RV A r) :
    D A (fun t => live M G B (i t) (r t)) :=
  (envD G a u).neg.and (openD (entryD (V.const _) a) (Num.const _) u).neg

def presents (H : M.obj) (p : Real M) (G B : M.obj) :=
  ∀ n x, live M G B n x →
    obs H p x = degree (imageAt M B n x) ∧ ¬ TLe p (imageAt M B n x) ∧
    showsName (IU821FO.entry M B n) x (imageAt M B n x)

theorem presentation (ad : AD M) (a : Maps M (degrees M) (degrees M) H)
    (e : forgets H p) : ∃ G B, (Fair M fun x => ∃ n, live M G B n x) ∧ presents H p G B := by
  obtain ⟨G,B,d,u⟩ := labeled_pieces ad a e
  refine ⟨G,B,d,fun n x h => ?_⟩
  obtain ⟨y,g,j,t⟩ := u n x h
  unfold imageAt; rw [picture_eq t]
  exact ⟨g,j,t⟩

theorem escapes_lower (ad : AD M) (d : diffuse H p) (q : Real M) :
    Fair M fun x => ¬ below M (obs H p x) (degree q) := by
  let r := fun (n : N M) x => obs H p x ≠ degree (downReal M q n)
  have e : dataD r := fun n x =>
    ((obsV H (RV.const _) x).eq (V.degree (downV (RV.const q) n))).neg
  apply (fair_all ad e (fun n => diffuse_avoids ad d _)).mono
  intro x hx u
  obtain ⟨y,_,h,_,_⟩ := show below M (obs H p x) (degree q) from u
  rw [h] at u
  obtain ⟨n,t⟩ := down_surj ((below_deg _ _).mp u)
  exact hx n (by rw [t,h])

end IU881.Freeze
