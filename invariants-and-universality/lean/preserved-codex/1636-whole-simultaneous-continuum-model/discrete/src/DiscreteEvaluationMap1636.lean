import DiscreteRecursion1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E u w z n m d e : V.obj}
namespace Discrete
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
open BorelHosts (Family Event)
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {D' : Tree V} {T' : Circle V}
variable {g h v R' S' : V.obj}
variable {P' : Words V A}
variable {μ : V.obj → V.obj → V.obj}

namespace Action
variable (P : Words V A) (D : Action V A)

theorem total : ∀ x, V.mem x P.W → ∃ y, V.mem y D.X ∧ build P D x y := by
  refine P.ind (fun x => ∃ y, V.mem y D.X ∧ build P D x y) (DP.some ((DP.mem (DF.here _) (DF.const _ _)).both (buildDP P D DF.input1 (DF.here _)))) ⟨_,D.mem,nil P D⟩ ?_
  · rintro a x h l ⟨y,u,e⟩
    exact ⟨_,D.closed h u,cons P D h l u e⟩

def SingleAt (x : V.obj) :=
  ∀ y z, V.mem y D.X → V.mem z D.X → build P D x y → build P D x z → y = z

theorem nil_eq (h : V.mem y D.X) (e : build P D V.empty y) : y = D.zero := by
  rcases unroll P D P.nil h e with s|⟨a,x,_,_,_,_,_,t,_⟩
  · exact s.2
  exact (P.ne a x t.symm).elim

theorem cons_eq (h : V.mem a A) (l : V.mem x P.W) (b : V.mem y D.X)
    (e : build P D (P.push a x) y) :
    ∃ u, V.mem u D.X ∧ build P D x u ∧ y = D.step a u := by
  rcases unroll P D (P.cons h l) b e with t|⟨k,z,v,m,s,j,d,r,w⟩
  · exact (P.ne _ _ t.1).elim
  obtain ⟨rfl,rfl⟩ := P.inj h m l s r
  exact ⟨_,j,d,w⟩

theorem unique : ∀ x, V.mem x P.W → SingleAt P D x := by
  refine P.ind (SingleAt P D) ?_ ?_ ?_
  · unfold SingleAt
    apply DP.every
    apply DP.every
    apply DP.imp (by cells1634)
    apply DP.imp (by cells1634)
    apply DP.imp (buildDP P D DF.input2 DF.here1)
    exact (buildDP P D DF.input2 (DF.here _)).imp (DP.eq DF.here1 (DF.here _))
  · exact fun _ _ a b t u => (nil_eq P D a t).trans (nil_eq P D b u).symm
  intro a x h l k y z b c t u
  obtain ⟨p,r,s,rfl⟩ := cons_eq P D h l b t
  obtain ⟨q,v,w,rfl⟩ := cons_eq P D h l c u
  exact congrArg (D.step a) (k _ _ r v s w)

theorem run :
    ∃ f, V.Map f P.W D.X ∧ V.ev f V.empty = D.zero ∧ ∀ a x, V.mem a A → V.mem x P.W →
      V.ev f (P.push a x) = D.step a (V.ev f x) := by
  obtain ⟨r,g⟩ := V.defineRel P.W D.X (build P D) (buildDP P D DF.here1 (DF.here _))
  obtain ⟨f,m,b⟩ := select g (total P D)
  have s (x) (l : V.mem x P.W) : build P D x (V.ev f x) := by rw [ev_map m l];exact b x l
  refine ⟨_,m,nil_eq P D (ev_mem m P.nil) (s _ P.nil),fun a x h l => ?_⟩
  exact unique P D _ (P.cons h l) _ _ (ev_mem m (P.cons h l)) (D.closed h (ev_mem m l))
    (s _ (P.cons h l)) (cons P D h l (ev_mem m l) (s _ l))

end Action

end Discrete
end Interval
end IU1636.Relative
