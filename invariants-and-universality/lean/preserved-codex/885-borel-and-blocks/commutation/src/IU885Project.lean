import IU885Assoc

/-! Register programs reading a computably specified subsequence.
Their program is fixed before the oracle and the input index. -/

namespace InvariantsUniversality.Internal884.Q885
open ZF Column Machine
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {p a X Y b r c t x y z : M}

theorem initial_regs (i : M) (h : i ∈ₘ ωₘ) : ∃ r, Regs r ∧ Init i r := by
  obtain ⟨f,g,e⟩ := graph_of (a:=(ωₘ : M)) (b:=ωₘ) (fun _ y => y = ∅ₘ)
    (by iu884_formula) (fun _ _ => ⟨_,zero_nat,rfl⟩) (fun _ _ _ _ j k => j.trans k.symm)
  obtain ⟨r,l,w⟩ := register_set g zero_nat h
  exact ⟨r,l,w.1,fun _ u v => w.2 _ _ v ((e _ _).mpr ⟨u,rfl⟩)⟩

def Answer (p a : M) :=
  ∀ X u r i, At p X u a r → edge r ∅ₘ i →
  (i ∈ₘ X ∧ Runs p X u (num 1)) ∨ (¬i ∈ₘ X ∧ Runs p X u ∅ₘ)

theorem answer (a : M) : Build a (fun P => Answer P a) := by
  refine fork (L:=fun b c P => CodeAt P a (num 4) ∅ₘ b c)
    (T:=fun b P => CodeAt P b (num 1) ∅ₘ ∅ₘ ∅ₘ)
    (V:=fun c P => CodeAt P c ∅ₘ ∅ₘ ∅ₘ ∅ₘ)
    (fun _ _ hb hc => code (num_lt (by decide : 4 < 5)) zero_nat hb hc _)
    (fun _ _ => code (num_lt (by decide : 1 < 5)) zero_nat zero_nat zero_nat _)
    (fun _ _ => code (num_lt (by decide : 0 < 5)) zero_nat zero_nat zero_nat _) ?_
  intro b c hb hc P k l m Z u R i tr v
  by_cases q : i ∈ₘ Z
  · exact .inl ⟨q,(tr.ask k hb v (.inl ⟨q,rfl⟩)).finish l⟩
  · exact .inr ⟨q,(tr.ask k hc v (.inr ⟨q,rfl⟩)).finish m⟩

theorem projected (F : Index M → Index M) (h : Comp ∅ₘ (num 1) F)
    (e : ∀ j : Index M, j.val ∈ₘ Y ↔ (F j).val ∈ₘ X) : Computes X Y := by
  let S := fun P => ∀ j : Index M,
    (j.val ∈ₘ Y ∧ Runs P X j.val (num 1)) ∨ (¬j.val ∈ₘ Y ∧ Runs P X j.val ∅ₘ)
  have build : Build ∅ₘ S := by
    refine link (L:=fun b P => Action P ∅ₘ b ∅ₘ (num 1) F)
      (R:=fun b P => Answer P b) (fun _ k => h _ _ zero_nat k) (fun _ _ => answer _) ?_
    intro b _ P d a j
    obtain ⟨R,w,u⟩ := initial_regs j.val j.property
    obtain ⟨s,t,v⟩ := d j X j.val R (At.start w u) u.1
      (u.2 _ (num_nat 1) (num_ne (by decide : 0 < 1)).symm)
    show (j.val ∈ₘ Y ∧ Runs P X j.val (num 1)) ∨ (¬j.val ∈ₘ Y ∧ Runs P X j.val ∅ₘ)
    rw [e]
    exact a _ _ _ _ t v.1
  obtain ⟨q,_,u,t⟩ := build _ _ (Ready.empty (num_nat 1)) (num_lt (by decide : 0 < 1))
    (fun _ y => zero _ (edge_iff.mp y))
  obtain ⟨P,g,k⟩ := totalize u.1
  exact ⟨P,g,fun i hi => t P k ⟨i,hi⟩⟩

theorem first_projection (h : Interleave b r x) : Computes x b :=
  projected (push false) (push_comp ⟨zero_nat,num_nat 1,num_ne (by decide : 0 < 1)⟩ false)
    fun j => (read_even h j).symm

theorem middle_projection (h : Interleave c b t) (l : Interleave t r x) : Computes x b := by
  have m : PairOK (∅ₘ : M) (num 1) := ⟨zero_nat,num_nat 1,num_ne (by decide : 0 < 1)⟩
  exact projected _ (combine m (push_comp m true) (push_comp m false))
    fun j => ((read_even l _).trans (read_odd h j)).symm

theorem outside_projection (h : Interleave c b t) (l : Interleave t r x)
    (k : Interleave c r y) : Computes x y := by
  have m : PairOK (∅ₘ : M) (num 1) := ⟨zero_nat,num_nat 1,num_ne (by decide : 0 < 1)⟩
  apply projected (forkBit (fun j => push false (push false j)) (push true))
    (fork_comp m (combine m (push_comp m false) (push_comp m false)) (push_comp m true))
  intro i
  obtain ⟨d,j,rfl⟩ := Column.split i
  rw [atBit]
  cases d
  · exact (read_even k _).trans ((read_even l _).trans (read_even h _)).symm
  · exact (read_odd k _).trans (read_odd l _).symm

end InvariantsUniversality.Internal884.Q885
