import RelayAdvancedChild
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
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

def goodMove (V : ZFCModel.{0}) (P L T A Q N a R Y K F j u z : V.obj) :=
  Construction.Row V T j u z ∧ ∃ q, Bank13B2.Prefix V q j u ∧ V.atPair q j z ∧
    advanced V P L A Q N a R Y q K F

theorem dGoodMove (V : ZFCModel.{0}) [Countable V.obj] (P L T A Q N a R Y K F j u z : Nat) :
    V.D (fun s => goodMove V (s P) (s L) (s T) (s A) (s Q) (s N) (s a)
      (s R) (s Y) (s K) (s F) (s j) (s u) (s z)) := by
  unfold goodMove Construction.Row Bank13B2.Prefix
  apply D.both
  · obtain ⟨_,h⟩ := lineF T u j z
    exact ⟨_,h V⟩
  repeat first | apply dAdvanced | apply D.atPair | apply D.orderedEq | apply D.atom | apply D.both | apply D.some | apply D.every | apply D.iff

theorem goodMove_rel (V : ZFCModel.{0}) [Countable V.obj] (P L T A Q N a R X Y K F j : V.obj) :
    ∃ Z, V.Rel X (Rise.Choices V T) Z (goodMove V P L T A Q N a R Y K F j) := by
  obtain ⟨Z,h⟩ := V.relate X (Rise.Choices V T) (push P (push L (push T (push A (push Q
    (push N (push a (push R (push Y (push K (push F (V.env j))))))))))))
    (fun s => goodMove V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 11) (s 12) (s 13) (s 0) (s 1))
    (dGoodMove V 5 6 7 8 9 10 11 12 13 14 15 16 0 1)
  exact ⟨Z,h⟩

theorem Reindex.step_screen [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q R a) (m : Mounted s N₀ Y₀ U₀ S₀) (a₀ : V.mem a A)
    {d : Cross.Stage V P L T D₀ X Y (V.app f a)} {N' K' J' C' : V.obj}
    (o : Mounted d N' K' J' C')
    (r : preparedAt V P L A a Q X b N F) (n : namesRows V A f X N τ)
    (k₀ : boundedRows V A Y K) (k₁ : successorRows w.pick.1.c d R a τ K)
    (e : Rise.Restricted V L X B) :
    ∃ Z l, Screen V X B b Z ∧ V.Map l Z (Rise.Choices V T) ∧
      ∀ t, V.mem t Z → goodMove V P L T A Q N (V.succ a) R Y K F (V.app f a) t (V.app l t) := by
  let M : Presentation (internalOrder (cut_order d.it.orderOn d.left)) := ⟨X,B,fun _ => Iff.rfl,e⟩
  obtain ⟨_,h⟩ := goodMove_rel V P L T A Q N (V.succ a) R X Y K F (V.app f a)
  apply select_screen (graph_order M) (fun _ i => ((e _ _).mp i).1) r.1 h
  intro y y₀ l
  obtain ⟨G,g,r₁⟩ := generate (internalOrder d.it.orderOn) ((d.left _).mp y₀).1
  have hb := g.weaker _ r₁ _ ⟨g.valid _ r₁,((d.left _).mp r.1).1,((e _ _).mp l).2.2⟩
  obtain ⟨_,⟨p,p₁,p₀,⟨t,i,j⟩,_⟩,_⟩ := r.2.2.2 d.it.orderOn G g hb
  obtain ⟨u,u₁,v,h'⟩ := (d.before g).directed _ ⟨r₁,y₀⟩ _ ⟨i,(r.2.2.1.pair j).2⟩
  obtain ⟨q,z,q₁,u',qz,c⟩ := w.advanced_child sys s m a₀ o r n k₀ k₁ u₁.2
    (v.trans ((M.edge _ _).mp l)).2.2 h'.2.2 j p₀ p₁
  have row := last_row d.it ((d.right _).mp q₁).1 u' qz
  exact ⟨u,z,u₁.2,(M.edge _ _).mpr v,choice_bound row,row,q,u',qz,c⟩

end IU13B2.Dyadic.InternalTree.Loom
