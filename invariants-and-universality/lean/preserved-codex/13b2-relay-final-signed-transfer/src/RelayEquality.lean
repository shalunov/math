import RelayStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing

theorem NameSlice.equality (h : NameSlice M H A U f forms G)
    (vis : Visible e G₀ (ownFilter V A f G))
    {R v : E.obj} (u : Read.Evaluation E (e.j U) G₀ R v)
    (m : V.mem x A) (n : V.mem y A) :
    locallySame M G x y ↔ E.app v (collapsed e f x) = E.app v (collapsed e f y) := by
  obtain ⟨T,r⟩ := agreement_table h.c M.edges
  obtain ⟨B,b⟩ := E.cut (e.j U) (push (e.j U) (push (e.j T) (push G₀ (E.env v))))
    (fun s => valueMismatch E (s 1) (s 2) (s 3) (s 4) (s 0)) (by apply dValueMismatch)
  change ∀ i, E.mem i B ↔ E.mem i (e.j U) ∧ valueMismatch E (e.j U) (e.j T) G₀ v i at b
  have inU {a} (i : V.mem a A) := (collapse_cover h.c e).mpr ⟨_,i,rfl⟩
  have bad {a b₁} (l : V.mem a A) (k : V.mem b₁ A)
      (d : ¬ (locallySame M G a b₁ ↔ E.app v (collapsed e f a) = E.app v (collapsed e f b₁))) :
      E.mem (collapsed e f a) B :=
    (b _).mpr ⟨inU l,_,_,_,inU k,(u.map.2 _ (inU l)).2,(u.map.2 _ (inU k)).2,
      fun t => d ((selected_rows_iff h vis r l k).symm.trans t)⟩
  by_contra d
  obtain ⟨i,t,min⟩ := BinaryNames.raw_name_minimal u.trans
    (B := B) (fun _ l => ((b _).mp l).1) ⟨_,bad m n d⟩
  obtain ⟨i₀,j,_,_,j₀,l,k,w⟩ := (b i).mp t
  obtain ⟨a,s,rfl⟩ := (collapse_cover h.c e).mp i₀
  obtain ⟨b₀,s',rfl⟩ := (collapse_cover h.c e).mp j₀
  apply w
  rw [← map_at u.map l,← map_at u.map k,selected_rows_iff h vis r s s']
  apply h.step vis u s s'
  intro a' z z' b' z₁
  exact Classical.byContradiction fun d' =>
    min _ (bad z z₁ d') (Read.falls ((collapse_live h.c vis h.gen s z).mpr z'))

theorem NameSlice.membership (h : NameSlice M H A U f forms G)
    (vis : Visible e G₀ (ownFilter V A f G))
    {R v : E.obj} (u : Read.Evaluation E (e.j U) G₀ R v)
    (m : V.mem x A) (n : V.mem y A) :
    locallyFound M G x y ↔ E.mem (E.app v (collapsed e f x)) (E.app v (collapsed e f y)) := by
  rw [h.found m n,collapse_rule h.c vis h.gen u n]
  exact exists_congr fun _ => and_congr_right fun i => and_congr_right fun _ =>
    (h.equality vis u m i).trans eq_comm

end IU13B2.Dyadic.InternalTree.Loom
