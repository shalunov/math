import YuDCNative
import D8111Extraction

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

abbrev cantor (M : Model.{u}) : Chart M where
  X := Real M
  addr := Real.v
  box := M.power M.omega
  bound := fun x => (M.power_spec _ _).mpr x.sub
  near := Agree

def cant (M : Model.{u}) : Basis (cantor M) where
  norm := fun z => (view M z).v
  range := fun z => ⟨view M z,rfl⟩
  fix := fun r => congrArg Real.v (view_eq r)
  normD := fun h => (RV.view h).v
  front := fun z n => Cyl (view M z) n
  frontD := fun h d => cylD (RV.view h) d
  near := by
    intro r s n
    change Agree r s n ↔ Cyl (view M r.v) n = Cyl (view M s.v) n
    rw [view_eq,view_eq]
    exact (tab_prefix (n:=n) (bitIn r) (bitIn s)).symm

def leftR (M : Model.{u}) (z : M.obj) := view M (firstObj M z)
def rightR (M : Model.{u}) (z : M.obj) := view M (secondObj M z)
@[simp] theorem left_pair (r s : Real M) : leftR M (M.ordered r.v s.v) = r := by
  rw [leftR,fst_pair,view_eq]
@[simp] theorem right_pair (r s : Real M) : rightR M (M.ordered r.v s.v) = s := by
  rw [rightR,snd_pair,view_eq]

def sq (M : Model.{u}) : Basis (square M) where
  norm := fun z => M.ordered (leftR M z).v (rightR M z).v
  range := fun z => ⟨(leftR M z,rightR M z),rfl⟩
  fix := by
    rintro ⟨r,s⟩
    change M.ordered (leftR M (M.ordered r.v s.v)).v (rightR M (M.ordered r.v s.v)).v = _
    rw [left_pair,right_pair]; rfl
  normD := fun h => (RV.view (fstD h)).v.ord (RV.view (sndD h)).v
  front := fun z n => cp (Cyl (leftR M z) n) (Cyl (rightR M z) n)
  frontD := fun h d => (cylD (RV.view (fstD h)) d).cp (cylD (RV.view (sndD h)) d)
  near := by
    rintro ⟨r,s⟩ ⟨u,v⟩ n
    simp only [square,left_pair,right_pair,cp_iff,Cyl,tab_prefix (bitIn r) (bitIn u),
      tab_prefix (bitIn s) (bitIn v)]
    <;> rfl

def Visible (B : Basis C) (P : M.obj → Prop) :=
  Coded B (fun p => P (C.addr p))

theorem Visible.congr (p : Visible B P) (h : ∀ z, Q z ↔ P z) : Visible B Q :=
  coded_congr B p (fun _ => h _)
theorem Visible.neg (p : Visible B P) : Visible B (fun z => ¬P z) := coded_neg B p
theorem Visible.both (p : Visible B P) (q : Visible B Q) :
    Visible B (fun z => P z ∧ Q z) := coded_and B p q
theorem Visible.either (p : Visible B P) (q : Visible B Q) :
    Visible B (fun z => P z ∨ Q z) := coded_or B p q
theorem Visible.imp (p : Visible B P) (q : Visible B Q) :
    Visible B (fun z => P z → Q z) :=
  (p.neg.either q).congr fun _ => by exact ⟨fun h => (em _).elim (fun p => .inr (h p)) Or.inl,fun h p => h.elim (fun u => (u p).elim) id⟩
theorem Visible.iff (p : Visible B P) (q : Visible B Q) :
    Visible B (fun z => P z ↔ Q z) :=
  ((p.imp q).both (q.imp p)).congr fun _ => iff_iff_implies_and_implies

theorem opened (dc : DC M) (b : Basis C) (d : D (base M) P)
    (o : C.IsOpen (fun p => P (C.addr p))) : Visible b P := by
  obtain ⟨E,_,h⟩ := C.select_event d
  have e : C.test E = fun p => P (C.addr p) := funext fun p => propext (h p)
  rw [Visible,← e]
  exact coded_open b dc E (e.symm ▸ o)

theorem fixed (dc : DC M) (B : Basis C) (p : Prop) : Visible B (fun _ => p) := by
  by_cases h : p
  · exact opened dc B ((V.root M).eq (V.root M) |>.congr (fun _ => iff_of_true rfl h))
      fun _ t => ⟨0,fun _ _ => t⟩
  exact opened dc B (((V.root M).eq (V.root M)).neg.congr (fun _ => iff_of_false (not_not.mpr rfl) h))
    fun _ t => ⟨0,fun _ _ => t⟩

theorem someN (dc : DC M) {R : N M → M.obj → Prop} (d : FamilyD R)
    (h : ∀ n, Visible B (R n)) : Visible B (fun z => ∃ n, R n z) :=
  coded_union B dc d h

theorem everyN (dc : DC M) {R : N M → M.obj → Prop} (d : FamilyD R)
    (h : ∀ n, Visible B (R n)) : Visible B (fun z => ∀ n, R n z) :=
  (someN dc (B:=B) (R:=fun n z => ¬R n z) (fun i a => (d i a).neg)
    (fun n => (h n).neg)).neg.congr fun _ => not_exists_not.symm

def Internal (x : M.obj → Real M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {a : Γ → M.obj}, V A a → RV A (fun z => x (a z))

structure TapeMap (B : Basis C) (x : M.obj → Real M) : Prop where
  defn : Internal x
  coord : ∀ i, Visible B (fun z => bit (x z) i = 1)

theorem direct (dc : DC M) (b : Basis C) (d : Internal x)
    (e : ∀ p q n, C.near p q n → Agree (x (C.addr p)) (x (C.addr q)) n) :
    TapeMap b x := by
  refine ⟨d,fun i => opened dc b ((bitD (d (V.root M)) (Num.const _)).eq (Num.const _)) ?_⟩
  exact fun p g => ⟨S i,fun q h => (e p q _ h i (next i)).symm.trans g⟩

theorem input (dc : DC M) : TapeMap (cant M) (view M) :=
  direct dc _ (fun h => RV.view h) (by
    intro p q n h
    change Agree (view M p.v) (view M q.v) n
    rwa [view_eq,view_eq])

theorem left (dc : DC M) : TapeMap (sq M) (leftR M) :=
  direct dc _ (fun h => RV.view (fstD h)) (by
    rintro ⟨p,q⟩ ⟨r,s⟩ n h
    simp only [square,left_pair]; exact h.1)

theorem right (dc : DC M) : TapeMap (sq M) (rightR M) :=
  direct dc _ (fun h => RV.view (sndD h)) (by
    rintro ⟨p,q⟩ ⟨r,s⟩ n h
    simp only [square,right_pair]; exact h.2)

end IU8114.Transport
