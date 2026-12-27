import IU8101Baire

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace ProductSpace
variable {B : ProductSpace M} {x y z : M.obj} {a b c n m : N M} {P Q : M.obj → Prop}

def Definable (P : M.obj → Prop) :=
  ∀ {Δ : Type u} {U : Ctx M Δ} {x : Δ → M.obj}, V U x → D U (fun z => P (x z))
theorem Definable.neg (d : Definable (M:=M) P) : Definable (M:=M) (fun x => ¬ P x) :=
  fun v => (d v).neg

theorem small_of_local (ad : AD M) (d : Definable (M:=M) P)
    (e : ∀ a : N M, ∃ b, B.Ref b a ∧ B.Small (fun x => B.Ball b x ∧ P x)) : B.Small P := by
  let L := fun b => B.Small (fun x => B.Ball b x ∧ P x)
  have t {Δ : Type u} {U : Ctx M Δ} {j : Δ → N M} (h : Num U j) :
      D U (fun a => L (j a)) :=
    B.smallD (P:=fun a x => B.Ball (j a) x ∧ P x)
      ((B.ballD h.up.up (V.last _)).and (d (V.last _)))
  obtain ⟨r,g⟩ := sep M.omega (t (Num.norm (V.root M)).hi)
  have v (i b : N M) : M.mem (cp i b).v r ↔ L b := by
    rw [g,and_iff_right (cp _ _).ok,asN_v,hi_cp]
  have l : B.Dense r := by
    intro i a
    obtain ⟨b,k,u⟩ := e a
    exact ⟨b,(v i b).mpr u,k⟩
  have z : B.Small (fun x => ¬ B.Core r x) :=
    ⟨r,fun _ h => ((g _).mp h).1,l,fun _ _ h => h⟩
  let F := fun b x => L b ∧ B.Ball b x ∧ P x
  have w : IU8111DC.FamilyD F := fun j u => (t j).and ((B.ballD j u).and (d u))
  have k : ∀ n, B.Small (F n) := by
    intro i
    by_cases h : L i
    · exact Small.mono h (fun _ _ a => a.2)
    exact small_empty B (fun _ _ a => h a.1)
  apply (z.union (small_countable ad w k)).mono
  intro x _ hx
  by_cases m : B.Core r x
  · obtain ⟨b,h,f⟩ := m 0
    exact .inr ⟨b,(v _ _).mp h,f,hx⟩
  exact .inl m

theorem Local.mono (h : B.Local b P) (v : B.Ref a b)
    (e : ∀ x, M.mem x B.Y → P x → Q x) : B.Local a Q :=
  Small.mono h (fun x hx l => ⟨v x hx l.1,fun k => l.2 (e x hx k)⟩)
theorem Local.restrict (h : B.Local b P) (v : B.Ref a b) : B.Local a P :=
  h.mono v (fun _ _ u => u)
theorem Local.disjoint (h : B.Local b P) (p : B.Valid) :
    ¬ B.Local b (fun x => ¬ P x) := by
  intro k
  apply p.baire b
  apply (Small.union h k).mono
  intro x _ v
  by_cases s : P x
  · exact .inr ⟨v,not_not.mpr s⟩
  exact .inl ⟨v,s⟩

theorem local_of_dense (p : B.Valid) (ad : AD M) (d : Definable (M:=M) P)
    (v : ∀ c, B.Ref c b → ∃ a, B.Ref a c ∧ B.Local a P) : B.Local b P := by
  apply small_of_local ad (fun x => (B.ballD (Num.const b) x).and (d x).neg)
  intro k
  by_cases t : ∃ x, M.mem x B.Y ∧ B.Ball k x ∧ B.Ball b x
  · obtain ⟨_,hx,u,w⟩ := t
    obtain ⟨c,_,l,r⟩ := p.common hx u w
    obtain ⟨a,g,e⟩ := v c r
    exact ⟨a,g.trans l,Small.mono e (fun _ _ h => ⟨h.1,h.2.2⟩)⟩
  exact ⟨k,B.ref_self _,small_empty _ (fun x hx h => t ⟨x,hx,h.1,h.2.1⟩)⟩

theorem BP.negative (h : B.BP P) (p : B.Valid) (ad : AD M) (d : Definable (M:=M) P) :
    B.Local b (fun x => ¬ P x) ↔ ¬ ∃ a, B.Ref a b ∧ B.Local a P := by
  constructor
  · rintro l ⟨a,v,k⟩
    exact k.disjoint p (l.restrict v)
  intro u
  apply local_of_dense p ad d.neg
  intro c t
  obtain ⟨a,v,w⟩ := h c
  exact ⟨a,v,w.resolve_left (fun l => u ⟨a,v.trans t,l⟩)⟩

theorem BP.positive (h : B.BP P) (p : B.Valid) (ad : AD M) (d : Definable (M:=M) P) :
    ¬ B.Small P ↔ ∃ b, B.Local b P := by
  constructor
  · intro u
    apply byContradiction
    intro l
    apply u
    apply small_of_local ad d
    intro a
    have t := (h.negative (b:=a) p ad d).mpr (fun ⟨b,_,v⟩ => l ⟨b,v⟩)
    exact ⟨a,B.ref_self _,Small.mono t (fun _ _ r => ⟨r.1,not_not.mpr r.2⟩)⟩
  rintro ⟨b,v⟩ t
  exact v.disjoint p (Small.mono t (fun _ _ r => not_not.mp r.2))

theorem BP.neg (h : B.BP P) : B.BP (fun x => ¬ P x) := by
  intro a
  obtain ⟨b,e,k⟩ := h a
  exact ⟨b,e,k.symm.imp_right (fun t => t.mono (B.ref_self _) (fun _ _ => not_not.mpr))⟩
theorem BP.congr (h : B.BP P) (e : ∀ x, M.mem x B.Y → (P x ↔ Q x)) : B.BP Q := by
  intro a
  obtain ⟨b,v,w⟩ := h a
  exact ⟨b,v,w.imp (fun t => t.mono (B.ref_self _) (fun x hx => (e x hx).mp))
    (fun t => t.mono (B.ref_self _) (fun x hx => (not_congr (e x hx)).mp))⟩
theorem Open.bp (h : B.Open P) (p : B.Valid) : B.BP P := by
  intro a
  by_cases t : ∃ x, M.mem x B.Y ∧ B.Ball a x ∧ P x
  · obtain ⟨x,hx,v⟩ := t
    obtain ⟨b,_,l⟩ := ((p.ball_open a).inter h p).basis p hx v
    exact ⟨b,fun y hy u => (l y hy u).1,.inl (small_empty _
      (fun y hy u => u.2 (l y hy u.1).2))⟩
  exact ⟨a,B.ref_self _,.inr (small_empty _ (fun x hx u => t ⟨x,hx,u.1,not_not.mp u.2⟩))⟩
end ProductSpace
end IU8101.FO
