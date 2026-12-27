import IU8101BaireProperty

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace ProductSpace
variable {B : ProductSpace M} {x y z : M.obj} {a b c n m : N M} {P Q : M.obj → Prop}

/-- A nowhere dense set in the given topology, tested on the numbered
nonempty basis. -/
def Thin (B : ProductSpace M) (P : M.obj → Prop) :=
  ∀ a : N M, ∃ b, B.Ref b a ∧ ∀ x, M.mem x B.Y → B.Ball b x → ¬ P x

theorem small_cover (p : B.Valid) :
    B.Small P ↔ ∃ G, On M M.omega G ∧
      (∀ i : N M, M.sub (read M G i.v) B.Y ∧ B.Open (fun x => ¬ M.mem x (read M G i.v)) ∧
        B.Thin (fun x => M.mem x (read M G i.v))) ∧
      ∀ x, M.mem x B.Y → P x → ∃ i : N M, M.mem x (read M G i.v) := by
  constructor
  · rintro ⟨r,_,d,w⟩
    let H := fun (i : N M) x => ¬ ∃ b : N M, M.mem (cp i b).v r ∧ B.Ball b x
    have v : V (base M) (fun z => cut B.chart (H (asN M z))) := by
      apply cutV B.chart (T:=fun z => H (asN M z))
      unfold H
      repeat' first | with_reducible apply ballD | fo2
    obtain ⟨l,e⟩ := tab_spec M.omega v
    let G := tab M M.omega fun z => cut B.chart (H (asN M z))
    have t (i : N M) (x) : M.mem x (read M G i.v) ↔ M.mem x B.Y ∧ H i x := by
      unfold G
      rw [e _ i.ok,asN_v]
      apply Chart.part_spec (B:=B.Y)
      unfold H
      repeat' first | with_reducible apply ballD | fo2
    refine ⟨G,l,fun i => ⟨fun _ h => ((t i _).mp h).1,?_,?_⟩,fun x hx h => ?_⟩
    · intro x hx u
      obtain ⟨b,g,k⟩ := not_not.mp (show ¬ H i x from fun a => u ((t i x).mpr ⟨hx,a⟩))
      obtain ⟨n,f⟩ := p.ball_open b x hx k
      exact ⟨n,fun y hy s m => ((t i _).mp m).2 ⟨b,g,f y hy s⟩⟩
    · intro a
      obtain ⟨b,g,k⟩ := d i a
      exact ⟨b,k,fun x _ s m => ((t i x).mp m).2 ⟨b,g,s⟩⟩
    · obtain ⟨i,k⟩ := not_forall.mp (w x hx h)
      exact ⟨i,(t i x).mpr ⟨hx,k⟩⟩
  rintro ⟨G,_,d,k⟩
  let F := fun i b : N M => ∀ x, M.mem x B.Y → B.Ball b x → ¬ M.mem x (read M G i.v)
  have u : D (base M) (fun z => F (lo (asN M z)) (hi (asN M z))) := by
    unfold F
    repeat' first | with_reducible apply ballD | fo2
  obtain ⟨r,w⟩ := sep M.omega u
  have l (i b : N M) : M.mem (cp i b).v r ↔ F i b := by
    rw [w,and_iff_right (cp _ _).ok,asN_v,lo_cp,hi_cp]
  refine ⟨r,fun _ h => ((w _).mp h).1,fun i a => ?_,fun x hx t c => ?_⟩
  · obtain ⟨b,e,v⟩ := (d i).2.2 a
    exact ⟨b,(l i b).mpr v,e⟩
  obtain ⟨i,h⟩ := k _ hx t
  obtain ⟨b,g,v⟩ := c i
  exact (l i b).mp g _ hx v h

def Diff (P Q : M.obj → Prop) (x : M.obj) := ¬ (P x ↔ Q x)

theorem BP.approximate (h : B.BP P) (p : B.Valid) (ad : AD M) (d : Definable (M:=M) P) :
    ∃ U, M.sub U B.Y ∧ B.Open (fun x => M.mem x U) ∧ B.Small (Diff (M:=M) P (fun x => M.mem x U)) := by
  have e : D (base M) (fun x => ∃ b : N M, B.Ball b x ∧ B.Local b P) := by
    apply D.exN
    let j := Num.norm (V.last (base M))
    exact (B.ballD j (V.root M).up).and (B.localD (P:=fun _ => P) j (d (V.last _)))
  obtain ⟨U,v⟩ := sep B.Y e
  have w : B.Open (fun x => M.mem x U) := by
    intro x hx u
    obtain ⟨_,b,g,l⟩ := (v x).mp u
    obtain ⟨k,t⟩ := p.ball_open b _ hx g
    exact ⟨k,fun y hy s => (v y).mpr ⟨hy,b,t y hy s,l⟩⟩
  refine ⟨U,fun _ u => ((v _).mp u).1,w,?_⟩
  apply small_of_local ad (fun x => ((d x).iff (x.mem (V.const U))).neg)
  intro a
  obtain ⟨b,g,t⟩ := h a
  refine ⟨b,g,?_⟩
  rcases t with t|t
  · exact Small.mono t (fun x hx u => ⟨u.1,fun k => u.2
      (iff_of_true k ((v _).mpr ⟨hx,b,u.1,t⟩))⟩)
  apply Small.mono t
  intro x hx u
  refine ⟨u.1,fun l => u.2 (iff_of_false l (fun j => ?_))⟩
  obtain ⟨_,c,k,s⟩ := (v x).mp j
  obtain ⟨_,_,i,f⟩ := p.common hx u.1 k
  exact (s.restrict f).disjoint p (t.restrict i)

theorem bp_of_approx (p : B.Valid) (o : B.Open Q) (t : B.Small (Diff (M:=M) P Q)) :
    B.BP P := by
  intro a
  obtain ⟨b,l,h⟩ := o.bp p a
  refine ⟨b,l,?_⟩
  rcases h with h|h
  · left
    apply (Small.union t h).mono
    intro x _ u
    by_cases e : P x ↔ Q x
    · exact .inr ⟨u.1,fun v => u.2 (e.mpr v)⟩
    exact .inl e
  right
  apply (Small.union t h).mono
  intro x _ u
  by_cases e : P x ↔ Q x
  · exact .inr ⟨u.1,not_not.mpr (e.mp (not_not.mp u.2))⟩
  exact .inl e
end ProductSpace
end IU8101.FO
