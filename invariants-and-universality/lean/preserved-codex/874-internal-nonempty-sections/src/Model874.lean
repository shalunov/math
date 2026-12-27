import Member874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}
open FirstOrder FirstOrder.Language
open scoped IU.SmallTests

theorem sm_inductive (z : ZF B.toSets) (a : B.obj) :
    IU.SmallTests.InductiveSet a ↔ B.inductiveSet a := by
  constructor
  · rintro ⟨⟨u,g,t⟩,e⟩
    have h : u = B.empty := z.empty_ext g
    subst u
    exact ⟨t,fun i q => e i _ q (z.succ_mem · i)⟩
  · rintro ⟨u,e⟩
    refine ⟨⟨_,B.empty_spec,u⟩,fun i s h k => ?_⟩
    have w : s = B.succ i := B.ext _ _ (fun j => (k j).trans (z.succ_mem j i).symm)
    subst s
    exact e i h

theorem sm_omega (z : ZF B.toSets) : IU.SmallTests.Omega B.omega :=
  ⟨(sm_inductive z B.omega).mpr z.infinity.1,
    fun a h => z.infinity.2 a ((sm_inductive z a).mp h)⟩

theorem sm_sep (a : B.obj) (P : B.obj → Prop) (e : IU.SmallTests.Def1 P) :
    ∃ b, ∀ x, B.mem x b ↔ B.mem x a ∧ P x := by
  obtain ⟨t,h⟩ := e
  refine sep a ((formula_d t (v:=fun x => Sum.elim id (fun _ => x)) ?_).congr h)
  rintro (v|_)
  · exact V.const _
  · exact V.root _

theorem sm_repl (a : B.obj) (P : B.obj → B.obj → Prop) (e : IU.SmallTests.Def2 P)
    (s : ∀ x, B.mem x a → ∃! y, P x y) :
    ∃ b, ∀ y, B.mem y b ↔ ∃ x, B.mem x a ∧ P x y := by
  obtain ⟨t,h⟩ := e
  have d : D (base B).up (fun u => P u.1 u.2) := by
    refine (formula_d t (v:=fun u : B.obj × B.obj =>
      Sum.elim (Sum.elim id (fun _ => u.1)) (fun _ => u.2)) ?_).congr (fun _ => h _ _)
    rintro ((v|_)|_)
    · exact V.const _
    · exact (V.root B).up
    · exact V.last _
  obtain ⟨b,r⟩ := IU823FO.replace a (V.pick (r:=P) (V.const B.empty) d)
  refine ⟨b,fun y => (r _).trans (exists_congr fun x => and_congr_right fun g => ?_)⟩
  obtain ⟨w,k,l⟩ := s x g
  rw [pick_spec k l]
  exact ⟨fun v => v.symm ▸ k,l _⟩

theorem sm_zf (z : ZF B.toSets) : IU.SmallTests.ZF B.obj where
  ext := fun {_ _} h => B.ext _ _ h
  empty := ⟨_,B.empty_spec⟩
  pair := fun a b => ⟨_,B.pair_spec a b⟩
  union := fun a => ⟨_,B.union_spec a⟩
  power := fun a => ⟨_,B.power_spec a⟩
  infinity := ⟨_,(sm_omega z).1⟩
  foundation := by
    rintro a ⟨x,g⟩
    exact B.foundation a (fun e => B.empty_spec x (e ▸ g))
  sep := sm_sep
  repl := sm_repl

#print axioms sm_zf
#print axioms sm_omega
end IU874.Link
