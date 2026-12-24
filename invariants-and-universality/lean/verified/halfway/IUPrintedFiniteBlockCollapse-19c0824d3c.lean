import IUOrdinalConditionalSpine

open Set Function Ordinal Order
open scoped Classical
namespace InvariantsUniversality.Chapter1
noncomputable section
universe u v

theorem BlockTape.allEndpointsFinite {a : Ordinal.{u}} (B : BlockTape a) :
    {x | B.endpt x}.Finite := by
  induction B with
  | zero =>
    change {x : Ordinal.{u} | x=0}.Finite
    exact Set.finite_singleton _
  | @append b B len hp hpr ih =>
    have e : {x | (B.append len hp hpr).endpt x}=insert (b+len) {x | B.endpt x} := by
      ext x
      change (x=b+len ∨ B.endpt x) ↔ _
      exact (Set.mem_insert_iff).symm
    rw [e]
    exact ih.insert _

theorem BlockTape.zeroEndpoint {a : Ordinal.{u}} (B : BlockTape a) : B.endpt 0 := by
  induction B with
  | zero => rfl
  | append _ _ _ _ ih => exact Or.inr ih

def BlockTape.round {a : Ordinal.{u}} (B : BlockTape a) (x : Ordinal.{u}) : Ordinal.{u} :=
  sSup {q | B.endpt q ∧ q≤x}

theorem BlockTape.round_largest {a : Ordinal.{u}} (B : BlockTape a) (x : Ordinal.{u}) :
    B.endpt (B.round x) ∧ B.round x≤x ∧ ∀ q,B.endpt q→q≤x→q≤B.round x := by
  let K : Set Ordinal.{u} := {q | B.endpt q ∧ q≤x}
  let _ : Finite ↑K := (B.allEndpointsFinite.subset (fun _ h=>h.1)).to_subtype
  let _ : Nonempty ↑K := ⟨⟨0,B.zeroEndpoint,zero_le⟩⟩
  obtain ⟨q,hq⟩ := Finite.exists_max (fun q : K=>q.val)
  have bdd : BddAbove K := ⟨x,fun _ h=>h.2⟩
  have eq : B.round x=q.val :=
    le_antisymm (csSup_le' fun _ h=>hq ⟨_,h⟩) (le_csSup bdd q.property)
  rw [eq]
  exact ⟨q.property.1,q.property.2,fun y hy hx=>hq ⟨y,hy,hx⟩⟩

theorem BlockTape.round_eq_of_endpoint {a : Ordinal.{u}} (B : BlockTape a)
    {x : Ordinal.{u}} (h : B.endpt x) : B.round x=x :=
  ((B.round_largest x).2.1).antisymm ((B.round_largest x).2.2 x h le_rfl)

theorem BlockTape.locate_or_endpoint {a : Ordinal.{u}} (B : BlockTape a)
    {x : Ordinal.{u}} (hx : x≤a) :
    B.endpt x ∨ ∃ b len, b≤x ∧ x<b+len ∧ b+len≤a ∧ B.endpt b ∧
      Ordinal.IsPrincipal (·+·) len ∧ ∀ q,B.endpt q→ q≤b ∨ b+len≤q := by
  induction B with
  | zero =>
    have e : x=0 := hx.antisymm zero_le
    exact Or.inl e
  | @append b B len hp hpr ih =>
    by_cases top : x=b+len
    · exact Or.inl (Or.inl top)
    by_cases within : x≤b
    · rcases ih within with ep|⟨c,m,h₀,h₁,h₂,h₃,h₄,property⟩
      · exact Or.inl (Or.inr ep)
      · refine Or.inr ⟨c,m,h₀,h₁,h₂.trans le_self_add,Or.inr h₃,h₄,?_⟩
        rintro q (e|e)
        · exact Or.inr (h₂.trans (e ▸ le_self_add))
        · exact property q e
    · refine Or.inr ⟨b,len,le_of_not_ge within,lt_of_le_of_ne hx top,le_rfl,Or.inr B.top_endpt,hpr,?_⟩
      rintro q (h|h)
      · exact Or.inr h.ge
      · exact Or.inl (B.endpt_le h)

theorem BlockTape.round_on_block {a : Ordinal.{u}} (B : BlockTape a)
    {b len x : Ordinal.{u}} (h₀ : b≤x) (h₁ : x<b+len) (hB : B.endpt b)
    (apart : ∀ q,B.endpt q→q≤b ∨ b+len≤q) : B.round x=b := by
  have greatest := B.round_largest x
  refine le_antisymm ?_ (greatest.2.2 b hB h₀)
  rcases apart _ greatest.1 with le|n
  · exact le
  · exact (h₁.not_ge (n.trans greatest.2.1)).elim

theorem BlockTape.round_sameTail {a : Ordinal.{u}} (B : BlockTape a)
    {x : Ordinal.{u}} (hx : x≤a) :
    tail a (B.round x)=tail a x := by
  rcases B.locate_or_endpoint hx with he|⟨b,len,h₀,h₁,h₂,h₃,h₄,h₅⟩
  · rw [B.round_eq_of_endpoint he]
  · rw [B.round_on_block h₀ h₁ h₃ h₅,tail_round_down h₄ h₂ h₀ h₁]

theorem delete_fixes_after_block {b stop len x : Ordinal.{u}}
    (h₀ : b≤stop) (h₁ : stop<b+len) (hPr : Ordinal.IsPrincipal (·+·) len)
    (hx : b+len≤x) : deleteInterval b stop x=x := by
  have split : tail x stop=tail (b+len) stop+tail x (b+len) := by
    apply Ordinal.sub_eq_of_add_eq
    rw [← add_assoc,tail_add_of_le h₁.le,tail_add_of_le hx]
  rw [delete_of_stop_le h₀ (h₁.le.trans hx),split,← add_assoc,
    ← delete_of_stop_le h₀ h₁.le,delete_fixes_block_end h₀ h₁ hPr,tail_add_of_le hx]

/-- Operations actually used on the finite bank: they fix every
endpoint, preserve all observed cuts, and shorten each interval. -/
structure PrintedBlockCollapse {a : Ordinal.{u}} (B : BlockTape a) (J : Type v) where
  run : Ordinal.{u}→Ordinal.{u}
  monotone : Monotone run
  contracts : ∀ x,run x≤x
  fixed : ∀ x,B.endpt x → run x=x
  short : ∀ s t,tail (run t) (run s)≤tail t s
  cut_eq : ∀ x : J→Ordinal.{u},(∀ i,x i≤a)→∀ S,cut (run∘x) S=run (cut x S)

def PrintedBlockCollapse.identity {a : Ordinal.{u}} (B : BlockTape a) (J : Type v) :
    PrintedBlockCollapse B J :=
  ⟨id,monotone_id,fun _=>le_rfl,fun _ _=>rfl,fun _ _=>le_rfl,fun _ _ _=>rfl⟩

def PrintedBlockCollapse.comp {a : Ordinal.{u}} {B : BlockTape a} {J : Type v}
    (g f : PrintedBlockCollapse B J) : PrintedBlockCollapse B J := by
  refine ⟨g.run ∘ f.run,g.monotone.comp f.monotone,fun x=>(g.contracts _).trans (f.contracts x),?_,
    fun s t=>(g.short _ _).trans (f.short s t),?_⟩
  · intro x hx
    change g.run (f.run x)=x
    rw [f.fixed x hx,g.fixed x hx]
  · intro x hx U
    change cut (g.run ∘ (f.run ∘ x)) U=g.run (f.run (cut x U))
    have h : ∀ i,(f.run∘x) i≤a := fun i=>(f.contracts (x i)).trans (hx i)
    rw [g.cut_eq (f.run∘x) h U,f.cut_eq x hx U]

theorem PrintedBlockCollapse.round_invariant {a : Ordinal.{u}} {B : BlockTape a} {J : Type v}
    (f : PrintedBlockCollapse B J) (x : Ordinal.{u}) : B.round (f.run x)=B.round x := by
  have xg := B.round_largest x
  have fg := B.round_largest (f.run x)
  refine le_antisymm (xg.2.2 _ fg.1 (fg.2.1.trans (f.contracts x))) ?_
  have le := f.monotone xg.2.1
  rw [f.fixed _ xg.1] at le
  exact fg.2.2 _ xg.1 le

theorem printedBlockCollapse_single {a : Ordinal.{u}} (B : BlockTape a) (J : Type v)
    (x : Ordinal.{u}) (hx : x≤a) : ∃ f : PrintedBlockCollapse B J,f.run x=B.round x := by
  rcases B.locate_or_endpoint hx with he|⟨b,len,h₀,h₁,_,hB,hPr,hapt⟩
  · exact ⟨.identity B J,(B.round_eq_of_endpoint he).symm⟩
  · let f : PrintedBlockCollapse B J := ⟨deleteInterval b x,delete_mono b x,
        fun _=>delete_le_self h₀,fun q h=>by
          rcases hapt q h with le|le
          · exact delete_of_le_base h₀ le
          · exact delete_fixes_after_block h₀ h₁ hPr le,
        delete_shortens h₀,fun j hj U=>cut_deleteInterval hj h₀ U⟩
    exact ⟨f,(delete_of_between h₀ le_rfl).trans (B.round_on_block h₀ h₁ hB hapt).symm⟩

theorem printedBlockCollapse_finite {a : Ordinal.{u}} (B : BlockTape a) (J : Type v)
    (xs : List Ordinal.{u}) (hx : ∀ z∈xs,z≤a) :
    ∃ f : PrintedBlockCollapse B J,∀ x∈xs,f.run x=B.round x := by
  induction xs with
  | nil => exact ⟨.identity B J,fun _ h=>(List.not_mem_nil h).elim⟩
  | cons x xs ih =>
    obtain ⟨f,hf⟩ := ih fun z hz=>hx z (List.mem_cons_of_mem _ hz)
    obtain ⟨g,hg⟩ := printedBlockCollapse_single B J (f.run x)
      ((f.contracts x).trans (hx x List.mem_cons_self))
    refine ⟨g.comp f,?_⟩
    intro z hz
    change g.run (f.run z)=B.round z
    rcases List.mem_cons.1 hz with rfl|h
    · exact hg.trans (f.round_invariant _)
    · rw [hf _ h,g.fixed _ (B.round_largest _).1]

#print axioms printedBlockCollapse_finite
#print axioms BlockTape.round_sameTail
end
end InvariantsUniversality.Chapter1
