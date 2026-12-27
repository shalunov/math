import IU8101BasisOpen

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace ProductSpace
variable {B : ProductSpace M} {x y z : M.obj} {a b c n m : N M} {P Q : M.obj → Prop}

/-- A real gives one open set per row. A dense row lists a refinement
of each basic open. -/
def Dense (B : ProductSpace M) (r : M.obj) := ∀ i a : N M, ∃ b : N M,
  M.mem (cp i b).v r ∧ B.Ref b a
def Core (B : ProductSpace M) (r x : M.obj) := ∀ i : N M, ∃ b : N M,
  M.mem (cp i b).v r ∧ B.Ball b x
def Small (B : ProductSpace M) (P : M.obj → Prop) :=
  ∃ r, M.sub r M.omega ∧ B.Dense r ∧ ∀ x, M.mem x B.Y → P x → ¬ B.Core r x
def Local (B : ProductSpace M) (b : N M) (P : M.obj → Prop) :=
  B.Small (fun x => B.Ball b x ∧ ¬ P x)
def BP (B : ProductSpace M) (P : M.obj → Prop) :=
  ∀ a : N M, ∃ b : N M, B.Ref b a ∧ (B.Local b P ∨ B.Local b (fun x => ¬ P x))

theorem denseD (B : ProductSpace M) {r : Γ → M.obj} (v : V A r) :
    D A (fun z => B.Dense (r z)) := by
  unfold Dense
  repeat' first | with_reducible apply refD | fo2

theorem coreD (B : ProductSpace M) {r x : Γ → M.obj} (v : V A r) (u : V A x) :
    D A (fun z => B.Core (r z) (x z)) := by
  unfold Core
  repeat' first | with_reducible apply ballD | fo2

theorem smallD (B : ProductSpace M) {P : Γ → M.obj → Prop}
    (d : D A.up.up (fun z => P z.1.1 z.2)) : D A (fun z => B.Small (P z)) := by
  unfold Small Sets.sub
  apply D.ex
  apply D.and
  · fd
  apply D.and (B.denseD (V.last _))
  apply D.all
  exact ((V.last _).mem (V.const _)).imp (d.imp (B.coreD (V.last _).up (V.last _)).neg)

theorem localD (B : ProductSpace M) {b : Γ → N M} {P : Γ → M.obj → Prop}
    (n : Num A b) (d : D A.up.up (fun z => P z.1.1 z.2)) :
    D A (fun z => B.Local (b z) (P z)) :=
  B.smallD (P:=fun z x => B.Ball (b z) x ∧ ¬ P z x) ((B.ballD n.up.up (V.last _)).and d.neg)

theorem Small.mono (h : B.Small P) (e : ∀ x, M.mem x B.Y → Q x → P x) : B.Small Q := by
  obtain ⟨r,s,d,v⟩ := h
  exact ⟨r,s,d,fun x hx l => v x hx (e x hx l)⟩

theorem small_empty (B : ProductSpace M) (h : ∀ x, M.mem x B.Y → ¬ P x) : B.Small P :=
  ⟨M.omega,fun _ hi => hi,fun i a => ⟨a,(cp i a).ok,B.ref_self a⟩,
    fun x hx l => (h x hx l).elim⟩

theorem Small.union (h : B.Small P) (k : B.Small Q) : B.Small (fun x => P x ∨ Q x) := by
  obtain ⟨r,_,d,u⟩ := h
  obtain ⟨s,_,e,v⟩ := k
  let j := Num.norm (V.root M)
  obtain ⟨w,l⟩ := sep M.omega (D.or
    ((j.lo.lo.eq (Num.const 0)).and ((j.lo.hi.cp j.hi).v.mem (V.const r)))
    ((j.lo.lo.eq (Num.const 0)).neg.and ((j.lo.hi.cp j.hi).v.mem (V.const s))))
  have t (i b : N M) : M.mem (cp i b).v w ↔
      (lo i = 0 ∧ M.mem (cp (hi i) b).v r) ∨ (¬ lo i = 0 ∧ M.mem (cp (hi i) b).v s) := by
    rw [l,and_iff_right (cp _ _).ok,asN_v,lo_cp,hi_cp]
  refine ⟨w,fun _ h => ((l _).mp h).1,fun i a => ?_,fun x hx h c => ?_⟩
  · by_cases z : lo i = 0
    · obtain ⟨b,m,j⟩ := d (hi i) a
      exact ⟨b,(t i b).mpr (.inl ⟨z,m⟩),j⟩
    obtain ⟨b,m,j⟩ := e (hi i) a
    exact ⟨b,(t i b).mpr (.inr ⟨z,m⟩),j⟩
  rcases h with h|h
  · apply u _ hx h
    intro i
    obtain ⟨b,m,j⟩ := c (cp 0 i)
    rw [t,lo_cp,hi_cp] at m
    exact ⟨b,(m.resolve_right (fun z => z.1 rfl)).2,j⟩
  apply v _ hx h
  intro i
  obtain ⟨b,m,j⟩ := c (cp (S 0) i)
  rw [t,lo_cp,hi_cp] at m
  exact ⟨b,(m.resolve_left (fun z => sn _ z.1)).2,j⟩

theorem small_countable (ad : AD M) {F : N M → M.obj → Prop}
    (d : IU8111DC.FamilyD F) (h : ∀ n, B.Small (F n)) :
    B.Small (fun x => ∃ n, F n x) := by
  let W := fun (i : N M) (r : Real M) => B.Dense r.v ∧
    ∀ x, M.mem x B.Y → F i x → ¬ B.Core r.v x
  have t : IU821FO.ChoiceDef M W := by
    intro Δ U i r n v
    have rv : V U (fun z => (r z).v) := v
    apply D.and (B.denseD rv)
    apply D.all
    exact ((V.last _).mem (V.const _)).imp
      ((d n.up (V.last _)).imp (B.coreD rv.up (V.last _)).neg)
  have q (i) : ∃ r, W i r := by
    obtain ⟨r,s,o⟩ := h i
    exact ⟨⟨r,s⟩,o⟩
  obtain ⟨G,g⟩ := IU821FO.real_choice ad t q
  let j := Num.norm (V.root M)
  obtain ⟨w,l⟩ := sep M.omega ((j.lo.hi.cp j.hi).v.mem
    (IU821FO.entryD (V.const G) j.lo.lo).v)
  have e (i b : N M) : M.mem (cp i b).v w ↔
      M.mem (cp (hi i) b).v (IU821FO.entry M G (lo i)).v := by
    rw [l,and_iff_right (cp _ _).ok,asN_v,lo_cp,hi_cp]
  refine ⟨w,fun _ h => ((l _).mp h).1,fun i a => ?_,?_⟩
  · obtain ⟨b,k,v⟩ := (g (lo i)).1 (hi i) a
    exact ⟨b,(e _ _).mpr k,v⟩
  rintro x hx ⟨n,b⟩ c
  apply (g n).2 _ hx b
  intro i
  obtain ⟨j,m,v⟩ := c (cp n i)
  rw [e,hi_cp,lo_cp] at m
  exact ⟨j,m,v⟩
end ProductSpace
end IU8101.FO
