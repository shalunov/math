import HiddenLC.Cover
import HiddenLC.Range
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace HiddenLC.Internal
open CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}
open Listing.Path (atTime timeD)
open FirstJump.Prescribed.Internal (OneGeneric)
open Representation (indexed)
open Reading Listing.Lottery Listing.Lottery.Shift
variable {P₁ Q₁ : Real M → Prop} {x y : Γ → Real M} {K₀ : Γ → N M}
variable {L₀ : Series M} {u' v z t h l r : N M}

/-- Internally many different prefix bins witnessed by finite computations.
Each witness may use a different last input. No totality is imposed. -/
def ManyPrefixes (p : Op M) (B : Real M) (w n k u : N M) :=
  (∀ i, i < n → Level k (look u i) ∧ ∃ G, InCyl G w ∧
    Shows (Consumer.queries (look u i)) (run p (graph (join B G)))) ∧
  ∀ i j, i < n → j < n → look u i = look u j → i = j

def Wide (p : Op M) (B : Real M) (w : N M) :=
  ∀ n, ∃ d, ∀ k, d ≤ k → ∃ u, ManyPrefixes p B w n k u

theorem manyPrefixesD (p : Op M) (b : RV C x) (w : Num C I) (n : Num C J)
    (k : Num C K₀) {Z₀ : Γ → N M} (u : Num C Z₀) :
    D C (fun z => ManyPrefixes p (x z) (I z) (J z) (K₀ z) (Z₀ z)) := by
  apply D.and
  · apply D.allN
    let i := Num.norm (V.last C)
    apply D.imp (i.lt n.up)
    apply D.and (levelD k.up (u.up.look i))
    apply D.exR
    let g := RV.view (V.last C.up)
    let a := (FnV.fixed (Consumer.queriesPC ident (M:=M)).1).call (u.up.look i).up
    exact (inCylD g w.up.up).and (showsD a (runD p (Listing.graphD (b.up.up.join g))))
  apply D.allN;apply D.allN
  let i := (Num.norm (V.last C)).up
  let j := Num.norm (V.last C.up)
  exact (i.lt n.up.up).imp ((j.lt n.up.up).imp
    (((u.up.up.look i).eq (u.up.up.look j)).imp (i.eq j)))

theorem wideD (p : Op M) (b : RV C x) (w : Num C I) :
    D C (fun z => Wide p (x z) (I z)) := by
  apply D.allN; apply D.exN; apply D.allN
  let k := Num.norm (V.last C.up.up)
  apply D.imp ((Num.norm (V.last C.up)).up.le k)
  apply D.exN
  exact manyPrefixesD p b.up.up.up.up w.up.up.up.up (Num.norm (V.last C)).up.up.up
    k.up (Num.norm (V.last C.up.up.up))

theorem Rich.wide (h : Rich p B w) : Wide p B w := by
  intro n
  obtain ⟨d,T,Z,z⟩ := h.samples n
  refine ⟨d,fun k y => ?_⟩
  let x := fun i => Cyl (atTime M Z i) k
  have o : Inside x := graph_exists (cylD (timeD (V.const Z) (Num.norm (V.root M))) (Num.const k))
  refine ⟨tab n x,fun i l => ?_,fun i j a b e => ?_⟩
  · obtain ⟨v,_,m⟩ := z.1 i l
    rw [look_tab o l]
    refine ⟨⟨_,rfl⟩,_,v,?_⟩
    rw [show run p (graph (join B (atTime M T i))) = graph (atTime M Z i) from m,
      Consumer.queries_spec]
    exact own _ _
  rw [look_tab o a,look_tab o b] at e
  exact all_distinct x n (fun i j t u v => z.separated t u y v.symm) i j a b e


end HiddenLC.Internal
