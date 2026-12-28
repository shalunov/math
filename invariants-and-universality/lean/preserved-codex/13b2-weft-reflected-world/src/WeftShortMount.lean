import WeftShortTable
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

theorem short_mount (sys : System V P L T D₀ φ ψ) (c : Cut V P J Q)
    (h : V.mem a V.omegaTwo) (j : V.mem a J) (o : V.Ordinal J)
    (l : Cut V P a Q₀) (r : Cut V P (V.succ a) R₀) (w : Iteration V Q L U D₀) :
    ∃ (s : Cross.Stage V Q L U D₀ Q₀ R₀ a) (N E X Y : V.obj), Mounted s N E X Y := by
  have l' := smaller_cut c o j l
  obtain ⟨r',k⟩ := short_tables sys.iter c h j o l r w
  obtain ⟨N,E,y,b⟩ := Construction.refresh sys h l
  obtain ⟨X,Y,t,v⟩ := Cross.Stage.uniform_receiver w h (next_coord h) l' r' N E
  have z := y _ _ t
  have u : Cross.Stage.Slice V Q₀ a U D₀ X Y :=
    ⟨fun p v i => (k.1 p v i).trans (z.1 p v i),z.2⟩
  obtain ⟨s,t₀⟩ := v u
  refine ⟨s,N,E,X,Y,t,u,?_⟩
  intro G g W
  obtain ⟨B,d,f⟩ := b (s.before g) W
  obtain ⟨e,x,n,a⟩ := t₀ g W B d f
  exact ⟨B,d,f,s.realize_slice g W u (local_realized _ t (s.before g) W B d f),
    e,x,factor_first x,n,a⟩

theorem first_sites (sys : System V P L T D₀ φ ψ) (c : Cut V P J Q)
    (i : V.mem J V.omegaOne) (n : V.mem V.empty J) :
    ∃ Q₀ R₀, (∃ s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty, ∃ N E X Y, Mounted s N E X Y) ∧
      ∃ U, ∃ s : Cross.Stage V Q L U D₀ Q₀ R₀ V.empty, ∃ N E X Y, Mounted s N E X Y := by
  obtain ⟨Q₀,l⟩ := cut_exists V P V.empty
  obtain ⟨R₀,r⟩ := cut_exists V P (V.succ V.empty)
  obtain ⟨U,w⟩ := truncation sys.iter c
  have o := ord_mem V.laws.omegaOne_spec.1.1 i
  have h := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _
    (V.laws.omegaOne_spec.1.1.1 _ i _ n)
  exact ⟨Q₀,R₀,mount sys h l r,U,short_mount sys c h n o l r w⟩

end IU13B2.Dyadic.InternalTree.Loom
