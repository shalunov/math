import CohenInternal.Stitch
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R V Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

def Recover (A B Z r : Real M) :=
  ∀ V S, TLe V (join B r) → TLe S (join B r) →
    MartinLof (join A V) S → TLe Z (join (join A V) S) → TLe Z (join A V)

/-- A piece of the failure section. V and S must be actual total graphs.
The reverse program is fixed but the final non-reducibility ranges over
all the internally indexed enumeration operators. -/
def Piece (v s y h z d : Op M) (n : N M) (x : Real M) :=
  Exactly v x ∧ Exactly s x ∧ ¬ Strike y s n x ∧
    run d (run h x) = run z x ∧ ¬Listing.Below (run z x) (run y x)

theorem piece_three (v s y h z d : Op M) (n : N M) : Three (Piece v s y h z d n) :=
  (exact_three v).both ((exact_three s).both ((avoid_three y s n).both
    ((decide_eq (F:=fun x => run d (run h x)) (G:=run z) (test_comp d h ident)
      (test_run z ident)).both (no_below_three y z))))

theorem piece_failure {a v s y h z d : Op M} (f : run a (graph (join B R)) = graph A)
    (g : run z (graph (join B R)) = graph Z) (u : Splice a v y) (w : Splice y s h)
    (t : Piece v s y h z d i (graph (join B R))) : ¬Recover A B Z R := by
  obtain ⟨⟨V,b⟩,⟨S,c⟩,k,r,o⟩ := t
  have l := u _ _ _ f b
  have m := w _ _ _ l c
  rw [m,g] at r
  rw [l,g,graph_iff] at o
  exact fun x => o (x V S (graph_iff.mp ⟨_,b⟩) (graph_iff.mp ⟨_,c⟩)
    ((strike_exact l c).mpr ⟨i,k⟩) (graph_iff.mp ⟨_,r⟩))

theorem failure_piece (a : TLe A B) (z : TLe Z B) (e : ¬Recover A B Z R) :
    ∃ E, PiThree B E ∧ E R ∧ ∀ r, E r → ¬Recover A B Z r := by
  unfold Recover at e
  obtain ⟨V,g⟩ := not_forall.mp e
  obtain ⟨S,h⟩ := not_forall.mp g
  obtain ⟨b,h⟩ := Classical.not_imp.mp h
  obtain ⟨c,h⟩ := Classical.not_imp.mp h
  obtain ⟨k,h⟩ := Classical.not_imp.mp h
  obtain ⟨l,m⟩ := Classical.not_imp.mp h
  obtain ⟨o,f⟩ := prior a
  obtain ⟨t,j⟩ := prior z
  obtain ⟨v,i⟩ := below_graph b
  obtain ⟨s,p⟩ := below_graph c
  obtain ⟨d,q⟩ := below_graph l
  obtain ⟨y,u⟩ := stitch o v
  obtain ⟨r,w⟩ := stitch y s
  have D := u _ _ _ (f R) i
  have J := w _ _ _ D p
  obtain ⟨n,K⟩ := (strike_exact D p).mp k
  refine ⟨_,native_three (piece_three v s y r t d n) B,⟨⟨_,i⟩,⟨_,p⟩,K,?_,?_⟩,
    fun x => piece_failure (f x) (j x) u w⟩
  · rwa [J,j]
  rwa [D,j,graph_iff]

theorem fixed_weak (a : TLe A B) (z : TLe Z B)
    (h : ∀ k, Thin (fun r => ¬Recover A B Z r) k) (u : WeakThree B R) : Recover A B Z R := by
  apply byContradiction
  intro e
  obtain ⟨E,t,x,v⟩ := failure_piece a z e
  exact u E t (fun k => (h k).sub v) x

theorem generic_weak
    (h : ∀ k, Thin (fun r => ¬Recover A (join A G) G r) k)
    (u : WeakThree (join A G) R) : Recover A (join A G) G R :=
  fixed_weak (join_l _ _) (join_r _ _) h u

end CohenWords.Internal
