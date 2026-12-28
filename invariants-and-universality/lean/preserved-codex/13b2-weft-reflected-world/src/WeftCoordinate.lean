import WeftResponses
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
variable {φ ψ θ ζ : Formula} {D₀ D₁ Γ π₀ Z J T₁ X₁ Y₁ : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets} {forms : List Formula}

theorem same_instruction (it : Iteration V P L T D₀) (sig : PriorSignals V ζ Γ Q L)
    (c : Cut V P J Q) (j : V.mem J V.omegaTwo) (g : Generic (internalOrder it.orderOn) I)
    (r : segment V I Q = G) (p₀ : V.mem p Q) (v : V.atPair p a x) :
    InstructionTest V ζ π Γ a x I ↔ InstructionTest V ζ π Γ a x G := by
  have eq (z i k n) : QueryBit V ζ π Γ a x I z i k n ↔ QueryBit V ζ π Γ a x G z i k n :=
    exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => cut_signals sig r p₀ v _
  have t := cut_observation (π := π) it sig c j g r (((c _).mp p₀).2 _ ⟨_,v⟩)
  unfold InstructionTest
  simp_rw [eq,t]

def LiteralAt (sys : System V P L T D₀ φ ψ) (g : Generic (internalOrder sys.iter.orderOn) I)
    (e : Inclusion V E) (k a : V.obj) (t : E.obj) :=
  ∃ Q R, ∃ s : Cross.Stage V P L T D₀ Q R a, ∃ N X Y S, Mounted s N X Y S ∧
    ∀ A : Stock (s.world g), ∀ n, V.mem n V.omega →
      (E.mem (e.j n) t ↔
        ∃ z ∈ s.active g A, MarkStem (s.world g) ((checkInclusion s.site (s.before g)).j k)
          z ((checkInclusion s.site (s.before g)).j n))

theorem prefix_decision [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (l : Grid V π) (z : Numbering V X k) (v : Workbook V φ θ P L π k Γ)
    (c : Encodes θ Printed) (d : Encodes ζ Rise.Light) (w : Watcher V ζ π Γ P B)
    (b : Cut V P J Q) (j : V.mem J V.omegaTwo)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn b)))
    (h : Generic (internalOrder (cut_order sys.iter.orderOn b)) G)
    {s : (extension M h).obj} (r : Collects (extension M h) ((checkInclusion M h).j V.omegaTwo)
      ((checkInclusion M h).j B) (filterObj M h) s) :
    let E := extension M h
    let e := checkInclusion M h
    let t := fun a => E.app s (e.j a)
    (∃ I, ∃ g : Generic (internalOrder sys.iter.orderOn) I, segment V I Q = G ∧
      ∀ a, V.mem a J → LiteralAt sys g e k a (t a)) ∧
    ∀ p, V.mem p Q → (p ∈ G ↔ ∀ a x, V.atPair p a x → At V e G ζ π Γ a x (t a)) := by
  intro E e t
  have sig := prior_signals sys v c b (ord_mem V.laws.omegaTwo_spec.1.1 j) ζ
  obtain ⟨I,g,y⟩ := extend_cut sys.iter j b h
  have inP : ∀ p ∈ G, V.mem p P := fun _ f => ((b _).mp (h.valid _ f)).1
  have sub := V.laws.omegaTwo_spec.1.1.1 _ j
  constructor
  · refine ⟨I,g,y,?_⟩
    intro a a₀
    obtain ⟨_,u⟩ := cut_exists V P a
    obtain ⟨_,m⟩ := cut_exists V P (V.succ a)
    obtain ⟨s',_,_,_,_,l'⟩ := mount sys (sub _ a₀) u m
    refine ⟨_,_,s',_,_,_,_,l',?_⟩
    intro W n n₀
    exact (unpack_digit M h w inP r (sub _ a₀) n₀).trans
      ((cut_observation sys.iter sig b j g y a₀ n).symm.trans (signals_here sys l v c d s' l' g W n₀))
  intro p p₀
  let N := Cross.graph sys.iter.orderOn
  obtain ⟨u,t₀⟩ := collect_stems (extension N g) ((checkInclusion N g).j V.omegaTwo)
    ((checkInclusion N g).j B) (filterObj N g)
  have b' : p ∈ G ↔ p ∈ I := by rw [←y]; exact and_iff_left p₀
  refine b'.trans (((tuple_inside sys l z v c d w N g t₀).2 _ ((b _).mp p₀).1).trans ?_)
  refine forall_congr' fun a => forall_congr' fun x => imp_congr_right fun k => ?_
  have a₀ := sub _ (((b _).mp p₀).2 _ ⟨_,k⟩)
  exact (test_response N g w (fun _ f => g.valid _ f) l t₀ a₀ x).trans
    ((same_instruction sys.iter sig b j g y p₀ k).trans (test_response M h w inP l r a₀ x).symm)

end IU13B2.Dyadic.InternalTree.Loom
