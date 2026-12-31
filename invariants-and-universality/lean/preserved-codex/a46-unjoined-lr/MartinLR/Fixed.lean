import MartinLR.Reduction
import FirstJump.Transfer.Internal

/-! Changing the input name need not preserve the point chosen by the first
test. For outputs above the input it does preserve that point's randomness.
We use just the one test over the actual output, via the A.4.5 Solovay
comparison and the one-code transport bound. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal (Cofinal Above AboveJump cofinal_cone)
open FirstJump.Minima.Internal (RandomMinimum universal)
open FirstJump.Transfer.Internal (rational_name comparison transport_pc transport_budget hit shift)
noncomputable section
namespace MartinLR
universe u
variable {M : Model.{u}} {x y m r A B : Real M} {F : Real M → M.obj}
  {H : Real M → Real M → Prop}
set_option maxHeartbeats 2200000

theorem change_minimum (l : TLe x A) (p : RandomMinimum x m)
    (q : RandomMinimum x r) (z : MartinLof A m) : MartinLof A r := by
  obtain ⟨a,u,ha⟩ := rational_name p.rational p.1
  obtain ⟨b,v,hb⟩ := rational_name q.rational q.1
  obtain ⟨k,_,s⟩ := comparison u v ha hb q.1
  intro f V w e t
  obtain ⟨U,⟨g,h,d⟩,c⟩ := transport_pc (U:=V) k ⟨f,w,e⟩ (Computes.trans l u) (Computes.trans l v)
  obtain ⟨n,j⟩ := z g U h d (transport_budget u v ha t c)
  exact ⟨shift n k,fun o => j ((c n m).mpr (hit u v ha hb s o))⟩

theorem preserves_iff_marks (l : Above F x) : Preserves F x ↔ PreservesMarks F x := by
  refine ⟨?_,fun t => t.fixed⟩
  intro g A e r t
  obtain ⟨m,h⟩ := minimum_exists x
  exact change_minimum (above_rep l e) h.mark t (g A e m h)

theorem preserves_cone (ad : AD M) (f : DegreeMap F)
    (a : OnCone (Above F)) (p : Cofinal (Preserves F)) : OnCone (Preserves F) := by
  refine cone_map (marks_cone ad f ?_) fun _ h => h.fixed
  exact often_map (cofinal_cone p a) fun _ h => (preserves_iff_marks h.2).mp h.1

def FixedCapture (H : Real M → Real M → Prop) (F : Real M → M.obj) (x : Real M) :=
  ∃ A B m, F x = degree A ∧ TLe x A ∧ ¬TLe (jump x) A ∧ H x B ∧
    LR A B ∧ Minimum x m ∧ ∀ n, OpenAt (Joint.test A) n m

theorem capture_iff_fixed : CaptureAt H F x ↔ FixedCapture H F x := by
  constructor
  · rintro ⟨A,B,r,e,l,n,h,v,q,c⟩
    obtain ⟨m,p⟩ := minimum_exists x
    refine ⟨A,B,m,e,l,n,h,v,p,?_⟩
    apply Classical.byContradiction
    intro u
    have s := change_minimum l p.mark q (((universal A).2.2.2 m).mpr u)
    exact ((universal A).2.2.2 r).mp s c
  rintro ⟨A,B,m,e,l,n,h,v,p,c⟩
  exact ⟨A,B,m,e,l,n,h,v,p.mark,c⟩

theorem fixed_reduction (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (g : OnCone (Raises F)) (b : Cofinal (BoundedAt H F)) (n : ¬OnCone (AboveJump F)) :
    OnCone (fun x => ¬AboveJump F x) ∧
      (Cofinal (FixedCapture H F) ∨ OnCone (Preserves F) ∧ Cofinal (StreamAt H F)) := by
  obtain ⟨h,c|t⟩ := reduction ad dc f g b n
  · exact ⟨h,Or.inl (often_map c fun _ => capture_iff_fixed.mp)⟩
  exact ⟨h,Or.inr t⟩

end MartinLR
