import YuBorelBank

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

open Program
variable {f : Real M → Real M} {F W : M.obj}

def available (f : Real M → Real M) (c x : Real M) :=
  ∃ y, degree (f (after c x)) = degree y ∧ MartinLof x y

theorem available_iff (f : Real M → Real M) (c x : Real M) :
    available f c x ↔ ∃ e, Passes x (f (after c x)) e := by
  constructor
  · intro v
    obtain ⟨q,b,t,_⟩ := (least_program _ _).mp v
    exact ⟨_,q,b,t⟩
  exact fun ⟨_,_,d,t⟩ => ⟨_,d,t⟩

theorem partial_program (dc : DC M) (m : RealMap f) (c : Real M) :
    Coded (cant M) (available f c) ∧
    (∀ i, Coded (cant M) (fun x => available f c x ∧ i = index x (f (after c x)))) ∧
    HasEvaluation (sq M) (fun p => available f c p.1 ∧ candidate f c p.1 = p.2) ∧
    ∀ x, available f c x →
      Finite.Implements (f (after c x)) (index x (f (after c x))) (bit (candidate f c x)) ∧
      degree (f (after c x)) = degree (candidate f c x) ∧ MartinLof x (candidate f c x) ∧
      ∀ i, i < index x (f (after c x)) → ¬Passes x (f (after c x)) i := by
  let a := input dc
  let b := (((a.joinMap (constant dc _ c)).jumpMap dc).comp dc m)
  let R := fun i z => Passes (view M z) (f (after c (view M z))) i
  have d : FamilyD R := fun i z => passesD (a.defn z) (b.defn z) i
  have h : Coded (cant M) (available f c) := whole
    ((someN dc d (a.passes dc b)).congr (fun _ => available_iff _ _ _))
  refine ⟨h,fun i => coded_and _ h (whole
    (P:=fun x => i = index x (f (after c x))) (least_index dc d (a.passes dc b) i)),?_,
    fun _ => (least_program _ _).mp⟩
  apply (coded_iff_evaluation _ _).mp
  exact coded_and _ (on_square (R:=fun x _ => available f c x)
    (((left dc).asChart dc).pull dc (to_borel _ h))) ((coded_iff_evaluation _ _).mpr
      (first_program_graph dc m c))

theorem bank_escapes (e : FixedInstance f F W) {s : Fn M}
    (p : Inside s) (b : Escapes M F (S 1) (ev 1) s) (x : Real M) :
    ∃ r, degree (f (after (code s) x)) = degree r ∧ ¬OpenAt (bank x) 0 r ∧ MartinLof x r := by
  have q : TLe (code s) (after (code s) x) := (join_r x _).trans (le_jump _)
  have a := bank_admissible (code s) x
  have t : ¬ Covers M F (after (code s) x) (bank x) :=
    fun v => refute_escape b (codeRead p q) ⟨_,v,a.1,a.2⟩
  obtain ⟨r,g⟩ := Classical.not_forall.mp t
  have h : Member M F (after (code s) x) r := not_not.mp fun k => g fun o => (k o).elim
  have z : ¬OpenAt (bank x) 0 r := fun j => g (fun _ => j)
  exact ⟨r,(e.members _ _).mp h,z,(bank_spec x).2.2.2.2.2.2 r z⟩

/-- This disjunction retains the actual board in either case. No decision
or existence principle is introduced as an additional hypothesis. -/
theorem board_outcome (dc : DC M) (m : RealMap f) (i : Invariant f) (l : ConeLaw f) :
    ∃ F W, FixedInstance f F W ∧
      ( (∃ s, Inside s ∧ Escapes M F (S 1) (ev 1) s ∧
          RealMap (candidate f (code s)) ∧ Invariant (candidate f (code s)) ∧
          HasEvaluation (sq M) (fun p => candidate f (code s) p.1 = p.2) ∧
          ∀ x, (∃ r, degree (f (after (code s) x)) = degree r ∧
                   ¬OpenAt (bank x) 0 r ∧ MartinLof x r) ∧
            MartinLof x (candidate f (code s) x) ∧
            ∀ j, j < index x (f (after (code s) x)) → ¬Passes x (f (after (code s) x)) j)
        ∨ ¬Decided M F (S 1) (ev 1)) := by
  obtain ⟨F,W,e⟩ := fixed_instance dc m i l
  refine ⟨F,W,e,?_⟩
  by_cases t : Decided M F (S 1) (ev 1)
  · obtain ⟨s,p,w⟩ := t.resolve_left e.no_block
    have v := escape_output e.members p w
    refine .inl ⟨s,p,w,candidate_map dc m _,?_,first_program_graph dc m _,
      fun x => ⟨bank_escapes e p w x,(v x).2⟩⟩
    exact fun x y a => (v x).1.symm.trans ((i _ _ (after_invariant _ x y a)).trans (v y).1)
  exact .inr t

end IU8114.Transport
