import IU4101RenderedRowCircuit

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawNameCircuit IU4101CircuitExtension Classical
noncomputable section
namespace IU4101NumericBorel
universe u
variable {M : Model.{u}} {R X : M.obj}
set_option maxHeartbeats 25000000
set_option maxRecDepth 9800
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def MapCode (f : N M → N M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {k : Γ → N M}, Num A k → Num A (fun t => f (k t))

def TestCode (f : N M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {k : Γ → N M}, Num A k → IU823FO.D A (fun t => f (k t))

/-- Every value of the actual internal numerical parameter has a specified
    gate in one founded model-internal evaluator on the original raw basis. -/
def Presented (R X : M.obj) (P : M.obj → N M → Prop) :=
  ∃ (E L : M.obj) (gate : N M → N M), MapCode gate ∧
    IU4101.Matrix M.omega E ∧ IU4101.Matrix M.omega L ∧ IU4101.Founded M.omega E ∧
    ∀ x, M.mem x X → ∃ t, IU4101.Eval M.omega R E L x t ∧
      ∀ k, M.mem (gate k).v t ↔ P x k

theorem Presented.congr {P Q : M.obj → N M → Prop} (h : Presented R X P)
    (f : ∀ x, M.mem x X → ∀ k, P x k ↔ Q x k) : Presented R X Q := by
  obtain ⟨E,L,g,d,me,ml,well,run⟩ := h
  refine ⟨E,L,g,d,me,ml,well,fun x hx => ?_⟩
  obtain ⟨t,ev,read⟩ := run x hx
  exact ⟨t,ev,fun k => (read k).trans (f x hx k)⟩

theorem Presented.pull {P : M.obj → N M → Prop} (h : Presented R X P)
    {f : N M → N M} (df : MapCode f) : Presented R X (fun x k => P x (f k)) := by
  obtain ⟨E,L,g,d,me,ml,well,run⟩ := h
  refine ⟨E,L,fun k => g (f k),fun dk => d (df dk),me,ml,well,fun x hx => ?_⟩
  obtain ⟨t,ev,read⟩ := run x hx
  exact ⟨t,ev,fun k => read (f k)⟩

theorem Presented.static (P : RawPlan M) {C : M.obj} (basis : Refined P C R)
    {B : N M → Prop} (dB : TestCode B) : Presented R P.X (fun _ k => B k) := by
  let bad (i j : N M) := ¬ B i ∧ j = topWord M
  obtain ⟨L,ml,well,ev⟩ := actual_negated_union_circuit R bad
    (fun d₁ d₂ => (dB d₁).neg.and (d₂.eq (Num.const (topWord M))))
  refine ⟨M.empty,L,id,fun dx => dx,empty_matrix M,ml,well,fun x hx => ?_⟩
  obtain ⟨t,e,r⟩ := ev x
  have top := (top_word_rows P basis x).mpr hx
  exact ⟨t,e,fun k => (r k).trans ⟨fun h => Classical.byContradiction
    fun f => h ⟨_,⟨f,rfl⟩,top⟩,fun h ⟨_,⟨f,_⟩,_⟩ => f h⟩⟩

theorem Presented.tag {P Q : M.obj → N M → Prop} (p : Presented R X P) (q : Presented R X Q) :
    Presented R X (fun x k => if lo k = 0 then P x (hi k) else Q x (hi k)) := by
  obtain ⟨E₀,L₀,g₀,d₀,m₀,n₀,f₀,ev₀⟩ := p
  obtain ⟨E₁,L₁,g₁,d₁,m₁,n₁,f₁,ev₁⟩ := q
  obtain ⟨E,L,m,n,f,h⟩ := IU4101CircuitUnion.actual_union E₀ L₀ E₁ L₁ m₀ n₀ m₁ n₁ f₀ f₁
  let g (k : N M) := if lo k = 0 then IU4101CircuitUnion.gate 0 (g₀ (hi k))
    else IU4101CircuitUnion.gate 1 (g₁ (hi k))
  refine ⟨E,L,g,?_,m,n,f,fun x hx => ?_⟩
  · intro Γ A k dk
    exact Num.cond (dk.lo.eq (Num.const 0)) ((Num.const 0).cp (d₀ dk.hi))
      ((Num.const 1).cp (d₁ dk.hi))
  obtain ⟨t₀,e₀,c₀⟩ := ev₀ x hx
  obtain ⟨t₁,e₁,c₁⟩ := ev₁ x hx
  obtain ⟨t,ev,a,b⟩ := h R x t₀ t₁ e₀ e₁
  refine ⟨t,ev,fun k => ?_⟩
  by_cases l : lo k = 0
  · simpa [g,l] using (a _).trans (c₀ (hi k))
  · simpa [g,l] using (b _).trans (c₁ (hi k))

theorem Presented.no_witness {P : M.obj → N M → Prop} (h : Presented R X P)
    {Rel : N M → N M → Prop} (dRel : NumRel Rel) :
    Presented R X (fun x i => ¬ ∃ j, Rel i j ∧ P x j) := by
  obtain ⟨E,L,f,df,me,ml,well,run⟩ := h
  let F (g d : N M) := lo g = 1 ∧ ∃ j, Rel (hi g) j ∧ d = old (f j)
  let I (_ _ : N M) : Prop := False
  let T (t : M.obj) (g : N M) := lo g = 1 → ¬ ∃ j, Rel (hi g) j ∧ M.mem (f j).v t
  have fc : NumRel F := by
    intro Γ A g d dg dd
    apply IU823FO.D.and (dg.lo.eq (Num.const 1))
    apply IU823FO.D.exN
    let j := Num.norm (V.last A)
    exact (dRel dg.up.hi j).and (dd.up.eq ((Num.const 0).cp (df j)))
  have ic : NumRel I := fun {_ _ _ _} _ _ => IU823FO.D.no _
  have tc : TruthRel T := by
    intro Γ A t g dt dg
    apply IU823FO.D.imp (dg.lo.eq (Num.const 1))
    apply IU823FO.D.neg
    apply IU823FO.D.exN
    let j := Num.norm (V.last A)
    exact (dRel dg.up.hi j).and ((df j).v.mem dt.up)
  have down (g d : N M) (e : F g d) : lo d < lo g := by
    obtain ⟨hg,j,_,rfl⟩ := e
    rw [hg,old,lo_cp]
    exact next 0
  obtain ⟨E',L',me',ml',wf,gen⟩ := extend E L me ml well fc ic tc down
  refine ⟨E',L',cp 1,fun d => (Num.const 1).cp d,me',ml',wf,fun x hx => ?_⟩
  obtain ⟨t,ev,out⟩ := run x hx
  have st (g : N M) (g0 : lo g ≠ 0) : T t g ↔ ¬ TestHit L R x I g ∧ ¬ EdgeHit E t F T g := by
    have inp : ¬ TestHit L R x I g := fun ⟨_,a,_⟩ => a.elim (fun a => g0 a.1) (fun a => a.2)
    rw [and_iff_right inp]
    have edge : EdgeHit E t F T g ↔ lo g = 1 ∧ ∃ j, Rel (hi g) j ∧ M.mem (f j).v t := by
      constructor
      · rintro ⟨d,h,rd⟩
        rcases h with h|⟨_,hg,j,h,rfl⟩
        · exact (g0 h.1).elim
        · exact ⟨hg,j,h,(old_read _ _ _).mp rd⟩
      · rintro ⟨hg,j,h,r⟩
        exact ⟨_,.inr ⟨g0,hg,j,h,rfl⟩,(old_read _ _ _).mpr r⟩
    rw [edge]
    exact not_and.symm
  obtain ⟨t',ev',r⟩ := gen R x t ev st
  refine ⟨t',ev',fun k => (r _).trans ((active_read _ _ (by simp [nz])).trans ?_)⟩
  have tr : T t (cp 1 k) ↔ ¬ ∃ j, Rel k j ∧ M.mem (f j).v t := by simp [T]
  exact tr.trans (not_congr (exists_congr fun j => and_congr Iff.rfl (out j)))

theorem Presented.neg {P : M.obj → N M → Prop} (h : Presented R X P) :
    Presented R X (fun x k => ¬ P x k) :=
  (h.no_witness (Rel:=(· = ·)) (fun a b => a.eq b)).congr (fun _ _ _ => by simp)

theorem Presented.exists_where {P : M.obj → N M → Prop} (h : Presented R X P)
    {Rel : N M → N M → Prop} (dRel : NumRel Rel) :
    Presented R X (fun x i => ∃ j, Rel i j ∧ P x j) :=
  (h.no_witness dRel).neg.congr (fun _ _ _ => not_not)

theorem Presented.all_where {P : M.obj → N M → Prop} (h : Presented R X P)
    {Rel : N M → N M → Prop} (dRel : NumRel Rel) :
    Presented R X (fun x i => ∀ j, Rel i j → P x j) :=
  (h.neg.no_witness dRel).congr (fun _ _ _ => by simp)

theorem Presented.or {P Q : M.obj → N M → Prop} (p : Presented R X P) (q : Presented R X Q) :
    Presented R X (fun x k => P x k ∨ Q x k) := by
  let Rel (i j : N M) := j = cp 0 i ∨ j = cp 1 i
  refine ((p.tag q).exists_where (Rel:=Rel) (fun a b =>
    (b.eq ((Num.const 0).cp a)).or (b.eq ((Num.const 1).cp a)))).congr (fun x hx i => ?_)
  constructor
  · rintro ⟨j,rfl|rfl,h⟩
    · exact .inl (by simpa using h)
    · exact .inr (by simpa [nz] using h)
  · rintro (p|q)
    · exact ⟨cp 0 i,.inl rfl,by simpa using p⟩
    · exact ⟨cp 1 i,.inr rfl,by simpa [nz] using q⟩

theorem Presented.and {P Q : M.obj → N M → Prop} (p : Presented R X P) (q : Presented R X Q) :
    Presented R X (fun x k => P x k ∧ Q x k) :=
  ((p.neg.or q.neg).neg).congr (fun _ _ _ => by simp)

end IU4101NumericBorel
