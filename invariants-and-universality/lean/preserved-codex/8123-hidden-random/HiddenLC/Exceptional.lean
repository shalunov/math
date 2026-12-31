import HiddenLC.TableReady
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

variable {d₀ : Op M}
def Miss (A : Real M) (p s d : Op M) (j w : N M) (P : Real M) :=
  Wide p (join A P) w ∧ ∀ u z, look u 1 = w → Commits A d j u z →
    ¬ Hits s (graph (join A P)) (cp (cp j (lo z)) u)

theorem missD (A : Real M) (p s d : Op M) (j : Num C I) (w : Num C J) (x₀ : RV C x) :
    D C (fun z => Miss A p s d (I z) (J z) (x z)) := by
  let b := (RV.const A).join x₀
  apply D.and (wideD p b w)
  apply D.allN;apply D.allN
  let v := (Num.norm (V.last C)).up
  let z := Num.norm (V.last C.up)
  apply D.imp ((v.look (Num.const 1)).eq w.up.up)
  have c := (commitsPC A d ident.left ident.right.left ident.right.right).localPred
    (j.up.up.cp (v.cp z))
  simp only [lo_cp,hi_cp] at c
  exact c.imp (hitsD s (Listing.graphD b.up.up) ((j.up.up.cp z.lo).cp v)).neg

/-- Internal separation for the exceptional event uses one table which
hits all colours. This excludes even an arbitrary target in the model. -/
theorem no_miss (ad : AD M) (l : FinitePaint p q)
    (c : ∀ i B, Hits s (graph B) i ↔ Covers q i B)
    (b : bit W 0 = 1) (r : SearchSpec A W 1 s d₀) (j w : N M) :
    Almost (fun P => ¬Miss A p s d₀ j w P) := by
  have defn : Region M (Miss A p s d₀ j w) := fun x => missD _ _ _ _ (Num.const _) (Num.const _) x
  intro k
  apply byContradiction; intro no
  have y : Positive (Miss A p s d₀ j w) :=
    ⟨k,fun t => no (t.sub fun _ u => not_not.mp u)⟩
  obtain ⟨v,d⟩ := FirstJump.Internal.Shifted.dense_cylinder ad defn y
  obtain ⟨a,va,_⟩ := add_cylinder 0 0 v
  obtain ⟨t,g,h⟩ := add_cylinder 1 a w
  have u : look t 0 = v := (h _ (next _)).trans va
  have m : Relative99 (Miss A p s d₀ j w) (look t 0) := by rw [u];exact d
  have f := table_ready (A:=A) ad l c b j t defn m (fun _ a => by rw [g];exact a.1)
  obtain ⟨z,k⟩ := (r j t).2.mp f
  obtain ⟨P,o,e⟩ := accepted_hits b ((r j t).1 z k) m
  exact o.2 t z g k e

theorem good_parameters (ad : AD M) (l : FinitePaint p q)
    (c : ∀ i B, Hits s (graph B) i ↔ Covers q i B)
    (b : bit W 0 = 1) (r : SearchSpec A W 1 s d₀) :
    Almost (fun P => ∀ j w, ¬Miss A p s d₀ j w P) := by
  let F := fun i P => ¬Miss A p s d₀ (lo i) (hi i) P
  have h : ChoiceDef M F := fun i x => (missD _ _ _ _ i.lo i.hi x).neg
  apply (Almost.countable ad h (fun _ => no_miss ad l c b r _ _)).mono
  intro P y j w
  simpa only [F,lo_cp,hi_cp] using y (cp j w)


end HiddenLC.Internal
