import D8111Compose

/-! The evaluated events form an internal sigma algebra. Countable
choice is used only for reals, before collecting evaluation objects. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

variable (B : Basis C)
def Coded (P : C.X → Prop) := ∃ r : Real M, Well r ∧ ∀ x, P x ↔ eval B r (C.addr x)
def Tracks (E : M.obj) (r : Real M) :=
  Well r ∧ ∀ z, M.mem (B.norm z) E ↔ eval B r (B.norm z)
theorem tracksD (u : V A a) (r : RV A x) : D A (fun v => Tracks B (a v) (x v)) := by
  apply D.and (wellD r); apply D.all
  let z := B.normD (V.last A)
  exact (z.mem u.up).iff (evalD B r.up z)
theorem test_norm {P : M.obj → Prop} (p : ∀ x, P (C.addr x)) (z : M.obj) : P (B.norm z) := by
  obtain ⟨x,h⟩ := B.range z
  rw [h]; exact p x
theorem tracks_iff (E : M.obj) :
    (∃ r, Tracks B E r) ↔ Coded B (C.test E) := by
  constructor
  · rintro ⟨r,h,g⟩
    exact ⟨r,h,fun x => by simpa only [B.fix,Chart.test] using g (C.addr x)⟩
  rintro ⟨r,h,g⟩
  exact ⟨r,h,test_norm B (P:=fun a => M.mem a E ↔ eval B r a) g⟩

theorem coded_congr {P Q : C.X → Prop} (p : Coded B P) (e : ∀ x, Q x ↔ P x) :
    Coded B Q := by
  obtain ⟨r,h,g⟩ := p
  exact ⟨r,h,fun x => (e x).trans (g x)⟩
theorem coded_neg {P : C.X → Prop} (p : Coded B P) :
    Coded B (fun x => ¬ P x) := by
  obtain ⟨r,h,g⟩ := p
  obtain ⟨q,d,e⟩ := comp_code B h
  exact ⟨q,d,fun x => (not_congr (g x)).trans (e _).symm⟩

theorem coded_or {P Q : C.X → Prop} (p : Coded B P) (q : Coded B Q) :
    Coded B (fun x => P x ∨ Q x) := by
  obtain ⟨r,h,g⟩ := p
  obtain ⟨s,t,u⟩ := q
  let F := fun i : N M => if i = 0 then r else s
  have d : ListIn F := by
    intro Γ A i n
    unfold RV F
    simp only [apply_ite Real.v]
    exact V.ite (n.eq (Num.const 0)) (V.const _) (V.const _)
  have w (i) : Well (F i) := by unfold F; split <;> assumption
  obtain ⟨a,b,e⟩ := union_code B (F:=F) d w
  refine ⟨a,b,fun x => Iff.trans ?_ (e _).symm⟩
  constructor
  · rintro (v|v)
    · exact ⟨0,by simpa only [F,ite_true] using (g x).mp v⟩
    exact ⟨S 0,by simpa only [F,ite_eq_right (sn _)] using (u x).mp v⟩
  rintro ⟨i,v⟩
  unfold F at v
  split at v
  · exact .inl ((g _).mpr v)
  exact .inr ((u _).mpr v)

theorem coded_and {P Q : C.X → Prop} (p : Coded B P) (q : Coded B Q) :
    Coded B (fun x => P x ∧ Q x) :=
  coded_congr B (coded_neg B (coded_or B (coded_neg B p) (coded_neg B q)))
    fun _ => ⟨fun h v => v.elim (fun a => a h.1) (fun a => a h.2),
      fun h => ⟨not_not.mp fun a => h (.inl a),not_not.mp fun a => h (.inr a)⟩⟩

def FamilyD (P : N M → M.obj → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {a : Γ → M.obj},
    Num A i → V A a → D A (fun v => P (i v) (a v))
def Names (P : N M → M.obj → Prop) (i : N M) (r : Real M) :=
  Well r ∧ ∀ z, P i (B.norm z) ↔ eval B r (B.norm z)

theorem choose_codes (dc : DC M) {P : N M → M.obj → Prop} (d : FamilyD P)
    (c : ∀ i, Coded B (fun x => P i (C.addr x))) :
    ∃ G H : M.obj, ExactSeq M H ∧ ∀ i : N M,
      Names B P i (entry M G i) ∧ Evaluation B (entry M G i) (read M H i.v) := by
  have t : ChoiceDef M (Names B P) := by
    intro Γ A i r n v
    apply D.and (wellD v)
    apply D.all
    let z := B.normD (V.last A)
    exact (d n.up z).iff (evalD B v.up z)
  have b (i) : ∃ r, Names B P i r := by
    obtain ⟨r,h,e⟩ := c i
    exact ⟨r,h,test_norm B (P:=fun a => P i a ↔ eval B r a) e⟩
  obtain ⟨G,g⟩ := selectReal (dc_choice dc) t b
  obtain ⟨H,h,j⟩ := values_sequence B (F:=entry M G)
    (fun n => entryD (V.const _) n) (fun i => (g i).1)
  exact ⟨G,H,h,fun i => ⟨g i,j i⟩⟩

theorem coded_union (dc : DC M) {P : N M → M.obj → Prop} (d : FamilyD P)
    (c : ∀ i, Coded B (fun x => P i (C.addr x))) :
    Coded B (fun x => ∃ i, P i (C.addr x)) := by
  obtain ⟨G,H,_,t⟩ := choose_codes B dc d c
  have w (i) := (t i).1.1
  obtain ⟨r,h,e⟩ := union_code B (F:=entry M G) (fun n => entryD (V.const _) n) w
  refine ⟨r,h,fun x => Iff.trans (exists_congr fun i => ?_) (e _).symm⟩
  have u := (t i).1.2 (C.addr x)
  rw [B.fix] at u
  exact u

def good (E : M.obj) (k : N M) :=
  ∀ z, CylTest B (B.norm z) k → M.mem (B.norm z) E
theorem goodD (u : V A a) (n : Num A i) : D A (fun v => good B (a v) (i v)) := by
  apply D.all
  let z := B.normD (V.last A)
  exact (cylTestD B z n.up).imp (z.mem u.up)
theorem coded_open (dc : DC M) (E : M.obj) (p : C.IsOpen (C.test E)) :
    Coded B (C.test E) := by
  let P := fun k z => good B E k ∧ CylTest B z k
  have d : FamilyD P := fun n u => (goodD B (V.const _) n).and (cylTestD B u n)
  have c (i) : Coded B (fun x => P i (C.addr x)) := by
    by_cases b : good B E i
    · obtain ⟨r,h,g⟩ := cylinder_code B i
      exact ⟨r,h,fun x => (and_iff_right b).trans (g _).symm⟩
    obtain ⟨r,h,g⟩ := cylinder_code B 0
    refine ⟨r,h,fun x => Iff.trans ?_ (g _).symm⟩
    exact ⟨fun v => (b v.1).elim,fun v => (v.1 rfl).elim⟩
  apply coded_congr B (coded_union B dc d c)
  intro x
  constructor
  · intro m
    obtain ⟨n,u⟩ := p x m
    obtain ⟨k,v⟩ := cylinder_basis B x n
    refine ⟨k,test_norm B (P:=fun z => CylTest B z k → M.mem z E)
      (fun y t => u y ((v y).mp t)),(v x).mpr ((B.near _ _ _).mpr rfl)⟩
  rintro ⟨k,b,t⟩
  have g := b (C.addr x)
  rw [B.fix] at g
  exact g t

end IU8111DC
