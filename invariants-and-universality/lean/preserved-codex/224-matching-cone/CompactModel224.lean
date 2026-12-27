import Decisions224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
variable {E o y F : M.obj}
open IU224 (Action Preserves Layout UF Witness orbits out)
variable {i j t v s w p q h B C : M.obj}

/-- An internal family of relatively open sets in pointwise convergence.
    W relates the family index to the group element. -/
def RelativeOpen (M : Model.{u}) (J H B W : M.obj) :=
  ∀ z, M.mem z B → ∀ h, M.mem h H → M.atPair W z h →
    ∃ F, Head M J F ∧ ∀ g, M.mem g H →
      (∀ i, M.mem i F → read M g i = read M h i) → M.atPair W z g

def CoversH (M : Model.{u}) (H B W : M.obj) :=
  ∀ h, M.mem h H → ∃ z, M.mem z B ∧ M.atPair W z h

def CompactOn (M : Model.{u}) (J H : M.obj) :=
  ∀ B W, RelativeOpen M J H B W → CoversH M H B W →
    ∃ F, Head M B F ∧ CoversH M H F W

theorem compact_orbits (act : Action M J H) (c : CompactOn M J H) : FiniteOrbits M J H := by
  intro j hj
  obtain ⟨W,hW⟩ := sep (IU224.Cross M J H)
    (p:=fun z => ∃ i h, z = M.ordered i h ∧ read M h j = i) (by fo)
  have w (i h) : M.atPair W i h ↔ (M.mem i J ∧ M.mem h H) ∧ read M h j = i := by
    rw [Sets.atPair,hW,← Sets.atPair,IU224.cross_mem]
    refine and_congr_right fun _ => ⟨?_,fun r => ⟨i,h,rfl,r⟩⟩
    rintro ⟨x,y,e,f⟩
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) e
    exact f
  have sub : M.sub (single M j) J := fun _ ht => (single_mem.mp ht).symm ▸ hj
  obtain ⟨F,hF,t⟩ := c J W
    (fun i hi h _ a => ⟨_,⟨sub,single_fin _ _⟩,fun g hg e =>
      (w i g).mpr ⟨⟨hi,hg⟩,(e _ (single_mem.mpr rfl)).trans ((w _ _).mp a).2⟩⟩)
    (fun h hh => ⟨_,(act.maps h hh).1 j hj,(w _ _).mpr ⟨⟨(act.maps h hh).1 j hj,hh⟩,rfl⟩⟩)
  obtain ⟨B,b⟩ := sep F (p:=fun i => ∃ h, M.mem h H ∧ read M h j = i) (by fo)
  refine ⟨B,fin_sub hF.2 (fun _ u => ((b _).mp u).1),fun i =>
    (b i).trans ⟨And.right,?_⟩⟩
  rintro ⟨h,hh,rfl⟩
  obtain ⟨x,hx,e⟩ := t h hh
  exact ⟨((w _ _).mp e).2.symm ▸ hx,h,hh,rfl⟩

theorem compact_align (c : CompactOn M J H)
    (ok : ∀ F, Head M J F → ∃ h, M.mem h H ∧ ∀ j, M.mem j F →
      read M q (read M h j) = read M p j) :
    IU224.same M J H p q := by
  obtain ⟨W,hW⟩ := sep (IU224.Cross M J H)
    (p:=fun z => ∃ j h, z = M.ordered j h ∧ read M q (read M h j) ≠ read M p j) (by fo)
  have w (j h) : M.atPair W j h ↔ (M.mem j J ∧ M.mem h H) ∧ read M q (read M h j) ≠ read M p j := by
    rw [Sets.atPair,hW,← Sets.atPair,IU224.cross_mem]
    refine and_congr_right fun _ => ⟨?_,fun r => ⟨j,h,rfl,r⟩⟩
    rintro ⟨x,y,e,f⟩
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) e
    exact f
  apply byContradiction
  intro ne
  have cov : CoversH M H J W := by
    intro h hh
    apply byContradiction
    intro no
    exact ne ⟨h,hh,fun j hj => byContradiction fun v =>
      no ⟨j,hj,(w _ _).mpr ⟨⟨hj,hh⟩,v⟩⟩⟩
  have op : RelativeOpen M J H J W := by
    intro j hj h _ t
    refine ⟨single M j,⟨fun _ u => (single_mem.mp u).symm ▸ hj,single_fin _ _⟩,fun g hg e =>
      (w _ _).mpr ⟨⟨hj,hg⟩,?_⟩⟩
    rw [e _ (single_mem.mpr rfl)]
    exact ((w _ _).mp t).2
  obtain ⟨F,u,a⟩ := c _ _ op cov
  obtain ⟨g,hg,m⟩ := ok F u
  obtain ⟨j,hj,b⟩ := a _ hg
  exact ((w _ _).mp b).2 (m _ hj)

end Joined224
